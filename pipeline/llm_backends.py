# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

"""
LLM backends for LLMwithLean.

Usage:
    from llm_backends import AnthropicBackend, HuggingFaceBackend, MLXBackend, OpenAICompatibleBackend, HumanInputBackend

    backend = AnthropicBackend(model_name="claude-sonnet-4-6")
    # or
    backend = HuggingFaceBackend(model_name="google/gemma-4-E4B-it")
    # or (Apple Silicon, local MLX model)
    backend = MLXBackend(model_name="mlx-community/gemma-4-e4b-it-bf16")
    # or (any OpenAI-compatible server, e.g. SGLang, vLLM, Ollama)
    backend = OpenAICompatibleBackend(base_url="http://localhost:30000/v1", model_name="default")
    # or (interactive: paste Lean code manually via stdin, useful for debugging)
    backend = HumanInputBackend()

    output = backend.generate(messages, max_new_tokens=4096, temperature=1.0)

OpenAICompatibleBackend — I-DLM-8B via SGLang example:

    # 1. Launch the server (requires CUDA compute capability >= 8.0):
    #    python -m sglang.launch_server \\
    #        --model-path yifanyu/I-DLM-8B \\
    #        --trust-remote-code --tp-size 1 --dtype bfloat16 \\
    #        --dllm-algorithm IDLMBlockN \\
    #        --dllm-algorithm-config inference/configs/idlm_blockN4_config.yaml \\
    #        --port 30000

    # 2. Use this backend:
    #    backend = OpenAICompatibleBackend(
    #        base_url="http://localhost:30000/v1",
    #        model_name="default",
    #    )
"""
import sys

import re
import threading


class AnthropicBackend:
    def __init__(self, model_name="claude-sonnet-4-6"):
        import anthropic
        self.model_name = model_name
        self.client = anthropic.Anthropic()

    def generate(self, messages, max_new_tokens=4096, temperature=1.0,
                 top_p=0.95, repetition_penalty=1.0, do_sample=True, verbose=True):
        # top_p, repetition_penalty and do_sample are not supported by the Anthropic API.
        # `verbose` is accepted because LLMwithLean.llm_inference passes it to every backend;
        # without it every call raised TypeError.
        # TODO(effort): --reasoning-effort is not forwarded to the API yet.
        response = self.client.messages.create(
            model=self.model_name,
            max_tokens=max_new_tokens,
            temperature=temperature,
            messages=messages,
        )
        # Join all text blocks rather than taking content[0], which is not a text block
        # when the response starts with a thinking block.
        return "".join(getattr(b, "text", "") for b in response.content
                       if getattr(b, "type", None) == "text")

    def generate_integer(self, messages, min_val, max_val, max_new_tokens=200):
        """Force the model to return an integer in [min_val, max_val] via tool use.

        Tool use with tool_choice={"type":"tool"} guarantees the model calls
        the tool, so the output is always a JSON-validated integer.
        """
        tools = [{
            "name": "select_solution",
            "description": f"Select the best solution by number ({min_val} to {max_val}).",
            "input_schema": {
                "type": "object",
                "properties": {
                    "solution_number": {
                        "type": "integer",
                        "description": f"The number of the best solution ({min_val} to {max_val}).",
                        "minimum": min_val,
                        "maximum": max_val,
                    }
                },
                "required": ["solution_number"],
            },
        }]
        response = self.client.messages.create(
            model=self.model_name,
            max_tokens=max_new_tokens,
            messages=messages,
            tools=tools,
            tool_choice={"type": "tool", "name": "select_solution"},
        )
        for block in response.content:
            if getattr(block, "type", None) == "tool_use" and block.name == "select_solution":
                val = block.input.get("solution_number")
                if isinstance(val, int) and min_val <= val <= max_val:
                    return val
        raise ValueError(
            f"AnthropicBackend.generate_integer: could not extract integer in "
            f"[{min_val}, {max_val}] from tool use response"
        )

    def __repr__(self):
        return f"AnthropicBackend(model_name={self.model_name!r})"


class HuggingFaceBackend:
    def __init__(self,
                 model_name="google/gemma-4-E4B-it",
                 torch_dtype=None):
        from transformers import AutoTokenizer, AutoModelForCausalLM
        import torch

        self.model_name = model_name

        if torch.backends.mps.is_available():
            # MPS (Apple Silicon Metal) has a hard 4 GB limit per temporary
            # NDArray.  Many large HuggingFace models allocate intermediate
            # buffers sized to max_position_embeddings (often 128K+ tokens),
            # which exceeds this limit and causes an unrecoverable abort.
            # MLXBackend is the correct choice for Apple Silicon inference.
            # HuggingFaceBackend falls back to CPU on MPS to stay functional.
            print("HuggingFaceBackend: MPS detected. Falling back to CPU to avoid "
                  "the 4 GB Metal NDArray limit. Use MLXBackend for Apple Silicon.")
            self.device = torch.device("cpu")
            if torch_dtype is None:
                torch_dtype = torch.float32
        elif torch.cuda.is_available():
            self.device = torch.device("cuda")
            if torch_dtype is None:
                torch_dtype = torch.bfloat16
        else:
            self.device = torch.device("cpu")
            if torch_dtype is None:
                torch_dtype = torch.float32

        print(f"HuggingFaceBackend: loading {model_name}")
        print(f"  device:    {self.device}")
        print(f"  dtype:     {torch_dtype}")
        self.tokenizer = AutoTokenizer.from_pretrained(model_name)
        self.model = AutoModelForCausalLM.from_pretrained(
            model_name,
            torch_dtype=torch_dtype,
        ).to(self.device)

        # Confirm where the model actually landed
        actual_device = next(self.model.parameters()).device
        actual_dtype  = next(self.model.parameters()).dtype
        print(f"  loaded on: {actual_device}  ({actual_dtype})")
        if str(actual_device) != str(self.device):
            print(f"  WARNING: model is on {actual_device}, not {self.device} — may be running on CPU!")

    # MPS (Apple Silicon) has a hard 4 GB limit per NDArray.
    # For bfloat16, the KV cache for a 4B model (28 layers, 8 KV heads, dim 256)
    # is ~2 * 28 * 8 * 256 * max_tokens * 2 bytes ≈ 0.23 MB per token.
    # So the safe ceiling is around 8192 tokens before we risk an abort.
    _MPS_MAX_NEW_TOKENS = 8192

    def generate(self, messages, max_new_tokens=4096, temperature=1.0,
                 top_p=0.95, repetition_penalty=1.0, do_sample=True, verbose=True):
        import torch
        from transformers import TextStreamer

        if str(self.device) == "mps" and max_new_tokens > self._MPS_MAX_NEW_TOKENS:
            print(f"[HuggingFaceBackend] WARNING: max_new_tokens={max_new_tokens} exceeds the MPS "
                  f"safe limit ({self._MPS_MAX_NEW_TOKENS}). Capping to avoid 4 GB tensor abort. "
                  f"Use --max-tokens to set a value within the limit.")
            max_new_tokens = self._MPS_MAX_NEW_TOKENS

        text = self.tokenizer.apply_chat_template(
            messages,
            tokenize=False,
            add_generation_prompt=True,
        )
        inputs = self.tokenizer(text, return_tensors="pt").to(self.device)
        input_ids = inputs.input_ids

        streamer = TextStreamer(self.tokenizer, skip_prompt=True, skip_special_tokens=True) if verbose else None

        effective_do_sample = do_sample and temperature > 0.0
        generate_kwargs = dict(
            input_ids=input_ids,
            max_new_tokens=max_new_tokens,
            do_sample=effective_do_sample,
            repetition_penalty=repetition_penalty,
            streamer=streamer,
        )
        if effective_do_sample:
            generate_kwargs["temperature"] = temperature
            generate_kwargs["top_p"] = top_p

        with torch.no_grad():
            output_ids = self.model.generate(**generate_kwargs)

        # Decode only the newly generated tokens
        new_tokens = output_ids[0][input_ids.shape[-1]:]
        return self.tokenizer.decode(new_tokens, skip_special_tokens=True)

    def generate_integer(self, messages, min_val, max_val, max_new_tokens=10):
        """Generate a single integer in [min_val, max_val] using a logits processor.

        Collects all token IDs that correspond to the valid choice strings
        (e.g. "1" … "10") plus individual digit characters, then restricts
        sampling to only those tokens at every generation step.  Greedy
        decoding (do_sample=False) is used so the output is deterministic.
        """
        import torch, re

        # Build allowed token ID set: encode each valid choice string and
        # all single-digit characters so multi-token numbers work step-by-step.
        allowed_ids: set[int] = set()
        for i in range(min_val, max_val + 1):
            for tid in self.tokenizer.encode(str(i), add_special_tokens=False):
                allowed_ids.add(tid)
        for ch in "0123456789":
            for tid in self.tokenizer.encode(ch, add_special_tokens=False):
                allowed_ids.add(tid)
        if self.tokenizer.eos_token_id is not None:
            allowed_ids.add(self.tokenizer.eos_token_id)

        allowed_list = list(allowed_ids)

        class _IntegerLogitsProcessor:
            def __call__(self, input_ids, scores):
                mask = torch.full_like(scores, float("-inf"))
                mask[:, allowed_list] = scores[:, allowed_list]
                return mask

        text = self.tokenizer.apply_chat_template(
            messages, tokenize=False, add_generation_prompt=True
        )
        inputs = self.tokenizer(text, return_tensors="pt").to(self.device)
        with torch.no_grad():
            output_ids = self.model.generate(
                input_ids=inputs.input_ids,
                max_new_tokens=max_new_tokens,
                do_sample=False,
                logits_processor=[_IntegerLogitsProcessor()],
            )
        new_tokens = output_ids[0][inputs.input_ids.shape[-1]:]
        generated = self.tokenizer.decode(new_tokens, skip_special_tokens=True).strip()
        m = re.search(r"([1-9][0-9]*)", generated)
        if m:
            val = int(m.group(1))
            if min_val <= val <= max_val:
                return val
        raise ValueError(
            f"HuggingFaceBackend.generate_integer: could not parse integer in "
            f"[{min_val}, {max_val}] from {generated!r}"
        )

    def __repr__(self):
        return f"HuggingFaceBackend(model_name={self.model_name!r})"


class MLXBackend:
    """
    Fast local inference on Apple Silicon via MLX.
    Install with: pip install mlx-lm

    Models are downloaded from HuggingFace the first time and cached.
    Many models have pre-quantised MLX versions, e.g.:
        mlx-community/gemma-3-4b-it-4bit
        mlx-community/Qwen2.5-7B-Instruct-4bit
    These are much smaller and faster than the full-precision HF versions.
    """
    def __init__(self, model_name="mlx-community/gemma-4-e4b-it-bf16", enable_thinking=False):
        import os
        from mlx_lm import load
        from transformers import AutoTokenizer
        self.model_name = model_name
        # Expand ~ and relative paths so mlx_lm treats it as a local path
        resolved = os.path.expanduser(model_name)
        load_arg = resolved if os.path.exists(resolved) else model_name
        print(f"MLXBackend: loading {load_arg} ...")
        self.model, self.tokenizer = load(load_arg)
        # Load a full HF tokenizer for chat template formatting.
        # Try the local/mlx path first; if its chat_template is missing,
        # fall back to the mlx-community HF repo, then the tokenizer bundled
        # with the mlx-lm loaded tokenizer wrapper.
        hf_source = model_name if not os.path.exists(resolved) else load_arg
        self.hf_tokenizer = AutoTokenizer.from_pretrained(hf_source)
        if self.hf_tokenizer.chat_template is None:
            self.hf_tokenizer = AutoTokenizer.from_pretrained(model_name)
        if self.hf_tokenizer.chat_template is None:
            # Last resort: use the tokenizer that mlx-lm loaded (its _tokenizer attr)
            inner = getattr(self.tokenizer, "_tokenizer", None)
            if inner is not None and getattr(inner, "chat_template", None) is not None:
                self.hf_tokenizer = inner
        if self.hf_tokenizer.chat_template is None:
            raise RuntimeError(
                f"Could not find a chat template for {model_name}. "
                "The model may not be instruction-tuned, or the tokenizer config is missing."
            )
        self.enable_thinking = enable_thinking
        print(f"MLXBackend: ready. chat_template: {'set' if self.hf_tokenizer.chat_template else 'MISSING'}")

    @staticmethod
    def _check_repetition(text):
        """
        Return the truncation point (char index) if *text* ends in a repetition
        loop, or None if no loop is detected.

        Two strategies:
        1. Line-level check with whitespace-stripped lines — catches indentation
           spirals (each cycle adds leading spaces) and exact line repetitions.
        2. Char-level check at multiple window sizes — catches token-level and
           long paragraph repetitions.
        """
        # --- Strategy 1: line-level repetition on stripped lines ---
        lines = text.splitlines(keepends=True)
        stripped = [l.lstrip() for l in lines]
        for win in range(1, 10):
            min_reps = 4 if win == 1 else 2
            for start in range(len(lines) - win * min_reps):
                chunk = stripped[start:start + win]
                if sum(len(s) for s in chunk) < 20:
                    continue
                reps_match = all(
                    stripped[start + win * r:start + win * (r + 1)] == chunk
                    for r in range(1, min_reps)
                )
                if reps_match:
                    return sum(len(l) for l in lines[:start + win])

        # --- Strategy 2: exact char-level repetition ---
        n = len(text)
        for window, min_repeats in ((50, 4), (150, 3), (400, 3), (600, 2), (1000, 2), (1500, 2)):
            needed = window * min_repeats
            for start in range(n - needed):
                candidate = text[start:start + window]
                if text[start:start + needed] == candidate * min_repeats:
                    return start + window

        return None

    def generate(self, messages, max_new_tokens=4096, temperature=1.0,
                 top_p=0.95, repetition_penalty=1.0, do_sample=True, verbose=True):
        from mlx_lm import stream_generate
        from mlx_lm.sample_utils import make_sampler, make_logits_processors

        template_kwargs = {}
        if self.enable_thinking:
            template_kwargs["enable_thinking"] = True
        prompt = self.hf_tokenizer.apply_chat_template(
            messages,
            tokenize=False,
            add_generation_prompt=True,
            **template_kwargs,
        )
        if verbose:
            print(f"[MLXBackend] prompt ({len(prompt)} chars):\n{prompt[:600]}\n...\n{prompt[-200:]}\n---")
        effective_temp = temperature if do_sample else 0.0
        penalty = repetition_penalty if repetition_penalty != 1.0 else None

        # Stream token-by-token so we can stop early when a repetition loop is
        # detected, rather than always consuming all max_new_tokens.
        output_chunks: list[str] = []
        total_text = ""
        check_every = 50  # check for loops every N new chars
        chars_since_check = 0
        stopped_early = False

        for chunk in stream_generate(
            self.model,
            self.tokenizer,
            prompt=prompt,
            max_tokens=max_new_tokens,
            sampler=make_sampler(temp=effective_temp, top_p=top_p),
            logits_processors=make_logits_processors(repetition_penalty=penalty),
        ):
            # stream_generate yields either str chunks or response objects
            text_chunk = chunk if isinstance(chunk, str) else getattr(chunk, "text", str(chunk))
            if verbose:
                print(text_chunk, end="", flush=True)
            output_chunks.append(text_chunk)
            total_text += text_chunk
            chars_since_check += len(text_chunk)

            if chars_since_check >= check_every:
                chars_since_check = 0
                cut = self._check_repetition(total_text)
                if cut is not None:
                    print(f"\n[MLXBackend] Repetition loop detected — stopping early at char {cut}.")
                    total_text = total_text[:cut]
                    stopped_early = True
                    break

        if not stopped_early:
            # Final check on the complete output
            cut = self._check_repetition(total_text)
            if cut is not None:
                print(f"\n[MLXBackend] Repetition loop detected — truncating at char {cut}.")
                total_text = total_text[:cut]

        return total_text

    def __repr__(self):
        return f"MLXBackend(model_name={self.model_name!r}, enable_thinking={self.enable_thinking})"


class OpenAICompatibleBackend:
    """
    Backend for any server that exposes an OpenAI-compatible /v1/chat/completions endpoint.

    Works with SGLang, vLLM, Ollama, LM Studio, and similar local servers.

    For I-DLM-8B (diffusion LM, requires NVIDIA GPU compute capability >= 8.0):
        Launch:
            python -m sglang.launch_server \\
                --model-path yifanyu/I-DLM-8B \\
                --trust-remote-code --tp-size 1 --dtype bfloat16 \\
                --dllm-algorithm IDLMBlockN \\
                --dllm-algorithm-config inference/configs/idlm_blockN4_config.yaml \\
                --port 30000
        Use:
            backend = OpenAICompatibleBackend(
                base_url="http://localhost:30000/v1",
                model_name="default",
            )
    """

    def __init__(self, base_url="http://localhost:30000/v1", model_name="default", api_key="EMPTY",
                 reasoning_effort="high"):
        try:
            from openai import OpenAI
        except ImportError:
            raise ImportError(
                "openai package is required for OpenAICompatibleBackend. "
                "Install it with: pip install openai"
            )
        self._OpenAI = OpenAI
        self.base_url = base_url
        self.model_name = model_name
        self.reasoning_effort = reasoning_effort
        # api_key defaults to "EMPTY" for local servers (vLLM, SGLang) that don't need auth.
        # Pass a real key or set OPENAI_API_KEY if connecting to a remote service.
        self.api_key = api_key
        # One OpenAI client (and therefore one httpx connection pool) per thread —
        # see the `client` property below for why a single shared client is unsafe
        # under pass@k's many concurrent worker threads.
        self._thread_local = threading.local()
        print(f"OpenAICompatibleBackend: connected to {base_url}, model={model_name!r}, reasoning_effort={reasoning_effort!r}")

    @property
    def client(self):
        """A per-thread OpenAI client.

        httpcore.ConnectionPool serializes all connection bookkeeping (assigning
        requests to connections, closing finished ones) through a single
        process-wide lock that has no timeout. Sharing one client across pass@k's
        ~256 concurrent worker threads means if any single thread wedges while
        holding that lock — observed in practice while closing an early-broken
        stream, see notes/isambard-hang-aug15.md — every other thread queues on
        the same lock forever, with no configured timeout able to catch it. A
        client per thread gives each thread its own lock, so a wedge is bounded
        to the one thread that hits it instead of taking down the whole batch.
        """
        client = getattr(self._thread_local, "client", None)
        if client is None:
            client = self._OpenAI(base_url=self.base_url, api_key=self.api_key)
            self._thread_local.client = client
        return client

    def _reasoning_template_kwargs(self):
        """Map self.reasoning_effort to GLM chat-template kwargs (sent via
        extra_body.chat_template_kwargs). 'none'/'off'/None disables thinking
        entirely (enable_thinking=False -> the template emits <think></think> and
        the model answers directly); any other value is passed through as
        reasoning_effort. NB GLM-5.2's template floors everything except 'high' at
        'max', so 'high' is the lowest *thinking* level and 'none' is the only way
        to go below it. Returns None when there's nothing to send."""
        if self.reasoning_effort in (None, "none", "off", "false"):
            return {"enable_thinking": False}
        return {"reasoning_effort": self.reasoning_effort}

    # ~3x the largest legitimate proof observed, and well under the ~968k point
    # where even the incremental degeneration scan below starts costing real time.
    _MAX_OUTPUT_CHARS = 400_000

    _FOREIGN_RE = re.compile(
        r'[一-鿿㐀-䶿가-힣ᄀ-ᇿ'
        r'؀-ۿऀ-ॿ฀-๿'
        r'\U00020000-\U0002A6DF]'
    )

    @classmethod
    def _check_word_salad(cls, text, min_start=500, start=None):
        """
        Detect vocabulary-flooding generation not caught by exact repetition: a
        foreign-script character (CJK, Arabic, …) after a generous preamble —
        unambiguous, since these should never appear in a Lean proof or its
        English/mathematical explanation. Explicitly allowed: Latin, Greek,
        mathematical operators (∀ ∃ → ≤ …), letterlike symbols (ℝ ℕ ℤ …), etc.

        `start` lets the caller resume from the last scanned offset so a
        streaming generation costs O(n) in total rather than O(n^2) — the old
        whole-buffer rescan every 80 chars is what let a 1.16M-char degenerate
        sample burn 2600s of pure Python and blow the 1800s per-batch budget.
        """
        if len(text) < min_start:
            return None
        begin = max(min_start, start if start is not None else min_start)
        m = cls._FOREIGN_RE.search(text, begin)
        return max(min_start, m.start()) if m else None

    @staticmethod
    def _check_indent_spiral(text, min_repeats=12):
        """
        Detect a line-repetition / indentation spiral by inspecting only the TAIL.

        `rsplit` with a maxsplit scans right-to-left and stops after the requested
        number of splits, so cost is O(tail) regardless of how long the output has
        grown — unlike a whole-buffer scan, which is both slow and (as originally
        written here) prone to false positives on legitimately repetitive proofs.

        NB: do NOT implement this with a fixed byte window (e.g. text[-8192:]). An
        indentation spiral can produce single lines longer than any fixed window,
        and the check then sees fewer than min_repeats lines and silently returns
        None — failing precisely on the worst cases. rsplit has no such blind spot.

        Requires >= min_repeats consecutive identical whitespace-stripped lines,
        which real Lean proofs do not produce. Returns the truncation index or None.
        """
        parts = text.rsplit("\n", min_repeats + 1)
        if len(parts) < min_repeats + 1:
            return None
        tail = parts[1:]
        stripped = [p.strip() for p in tail]
        while stripped and not stripped[-1]:
            stripped.pop()
            tail.pop()
        if len(stripped) < min_repeats:
            return None
        last = stripped[-1]
        if len(last) < 2:                       # ignore trivial lines like ")"
            return None
        if not all(s == last for s in stripped[-min_repeats:]):
            return None
        run = tail[-min_repeats:]
        return max(0, len(text) - (sum(len(p) for p in run) + len(run)))

    @classmethod
    def _check_degeneration(cls, text, start=None):
        """
        Returns a truncation index if the output is clearly degenerate, else None.

        Combines the foreign-script scan (incremental, resumable via `start`) with
        the tail-only indentation/line-repetition spiral check (always O(tail), so
        it doesn't need `start` to stay cheap). Returns the smaller non-None index.
        """
        salad_cut = cls._check_word_salad(text, start=start)
        spiral_cut = cls._check_indent_spiral(text)
        cuts = [c for c in (salad_cut, spiral_cut) if c is not None]
        return min(cuts) if cuts else None

    @staticmethod
    def _parse_context_overflow(error_message: str):
        """
        Parse a vllm/OpenAI 400 'max_tokens too large' error message.

        Returns the number of tokens still available (context_length - prompt_tokens),
        or None if the message doesn't match the expected pattern.

        Example message:
            "'max_tokens' … is too large: 16384. This model's maximum context length
             is 32768 tokens and your request has 17433 input tokens (16384 > 32768 - 17433)."
        """
        import re
        m = re.search(
            r"maximum context length is (\d+) tokens.*?(\d+) input tokens",
            error_message,
        )
        if m:
            ctx_len = int(m.group(1))
            prompt_tokens = int(m.group(2))
            return max(0, ctx_len - prompt_tokens)
        return None

    # Per-chunk read timeout: if the server goes silent for this many seconds,
    # treat it as a hang and raise an error.  Set high enough for the model to
    # think between tokens but low enough to avoid infinite waits.
    _STREAM_READ_TIMEOUT = 300.0  # seconds between successive chunks (model can think for minutes)
    _CONNECT_TIMEOUT     = 15.0   # seconds to establish the HTTP connection

    def _make_create_kwargs(self, messages, max_tokens, effective_temp, top_p, extra_body):
        import httpx
        return dict(
            model=self.model_name,
            messages=messages,
            max_tokens=max_tokens,
            temperature=effective_temp,
            top_p=top_p,
            stream=True,
            stream_options={"include_usage": True},
            timeout=httpx.Timeout(
                connect=self._CONNECT_TIMEOUT,
                read=self._STREAM_READ_TIMEOUT,
                write=self._CONNECT_TIMEOUT,
                pool=self._CONNECT_TIMEOUT,
            ),
            **({"extra_body": extra_body} if extra_body else {}),
        )

    def _create_stream(self, messages, max_tokens, effective_temp, top_p, extra_body):
        """Create the streaming completion, retrying up to 3 times on context overflow."""
        from openai import BadRequestError
        last_exc = None
        current_max_tokens = max_tokens
        for _ in range(4):
            try:
                return self.client.chat.completions.create(
                    **self._make_create_kwargs(messages, current_max_tokens, effective_temp, top_p, extra_body)
                )
            except BadRequestError as exc:
                available = self._parse_context_overflow(str(exc))
                if available is None or available <= 0:
                    raise
                current_max_tokens = max(256, available - 64)
                print(
                    f"[OpenAICompatibleBackend] Context overflow — prompt too long "
                    f"({available} tokens available). Retrying with max_tokens={current_max_tokens}.",
                    flush=True,
                )
                last_exc = exc
        raise last_exc

    def generate(self, messages, max_new_tokens=4096, temperature=1.0,
                 top_p=0.95, repetition_penalty=1.0, do_sample=True, verbose=True):
        # do_sample=False maps to temperature=0 (greedy)
        effective_temp = temperature if do_sample else 0.0

        # vllm accepts repetition_penalty and chat_template_kwargs via extra_body
        extra_body = {}
        if repetition_penalty != 1.0:
            extra_body["repetition_penalty"] = repetition_penalty
            if verbose:
                print(f"[OpenAICompatibleBackend] repetition_penalty={repetition_penalty} passed via extra_body")
        extra_body["chat_template_kwargs"] = self._reasoning_template_kwargs()

        import time
        t0 = time.perf_counter()
        stream = self._create_stream(messages, max_new_tokens, effective_temp, top_p, extra_body)

        output = ""
        reasoning_output = ""
        usage = None
        finish_reason = None
        check_every = 80
        chars_since_check = 0
        scan_pos = 500
        stopped_early = False
        saw_reasoning = False
        answer_started = False
        try:
            for chunk in stream:
                if chunk.choices and chunk.choices[0].finish_reason:
                    finish_reason = chunk.choices[0].finish_reason
                # With a server-side reasoning parser (e.g. --reasoning-parser glm45)
                # the model's thinking arrives as delta.reasoning_content. Stream it
                # for visibility (so a long, slow think doesn't look like a hang), but
                # do NOT add it to `output`: the pipeline extracts code from the clean
                # answer content only. getattr keeps this a no-op when no parser is
                # configured (reasoning_content absent).
                if chunk.choices:
                    _delta = chunk.choices[0].delta
                    # Different openai-SDK versions / serving stacks surface the
                    # thinking either as a direct attribute or inside model_extra, and
                    # under either name `reasoning_content` (vLLM/SGLang OpenAI path) or
                    # `reasoning` (some vLLM recipes) — check all four so thinking is
                    # never silently dropped.
                    _extra = getattr(_delta, "model_extra", None) or {}
                    reasoning = (getattr(_delta, "reasoning_content", None)
                                 or _extra.get("reasoning_content")
                                 or getattr(_delta, "reasoning", None)
                                 or _extra.get("reasoning"))
                    if reasoning:
                        # Keep the reasoning as a fallback: GLM-5.2 sometimes ends its
                        # turn entirely inside the think channel (empty `content`), and
                        # without this we'd return 0 chars (see salvage below).
                        reasoning_output += reasoning
                        if verbose:
                            if not saw_reasoning:
                                print("\n<think>", flush=True)
                                saw_reasoning = True
                            print(reasoning, end="", flush=True)
                if chunk.choices and chunk.choices[0].delta.content:
                    delta = chunk.choices[0].delta.content
                    if verbose:
                        if saw_reasoning and not answer_started:
                            print("\n</think>", flush=True)
                            answer_started = True
                        print(delta, end="", flush=True)
                    output += delta
                    chars_since_check += len(delta)
                    if len(output) > self._MAX_OUTPUT_CHARS:
                        print(f"[OpenAICompatibleBackend] Output exceeded "
                              f"{self._MAX_OUTPUT_CHARS} chars — truncating.", flush=True)
                        output = output[:self._MAX_OUTPUT_CHARS]
                        stopped_early = True
                        break
                    if chars_since_check >= check_every:
                        chars_since_check = 0
                        cut = self._check_degeneration(output, start=scan_pos)
                        scan_pos = len(output)
                        if cut is not None:
                            # Not verbose-gated — see isambard-bug.md change 5.
                            print(f"\n[OpenAICompatibleBackend] Degenerate output detected — stopping at char {cut}.",
                                  flush=True)
                            output = output[:cut]
                            stopped_early = True
                            break
                if hasattr(chunk, "usage") and chunk.usage is not None:
                    usage = chunk.usage
        except Exception as stream_exc:
            import httpx
            if isinstance(stream_exc, (httpx.ReadTimeout, httpx.ConnectTimeout,
                                       httpx.TimeoutException,
                                       httpx.RemoteProtocolError)):
                elapsed = time.perf_counter() - t0
                # Not verbose-gated: this is a rare, diagnostic error path — see
                # isambard-bug.md change 5 (pass@k runs with verbose=False were
                # completely silent on the failure path).
                print(
                    f"\n[OpenAICompatibleBackend] Stream interrupted after {elapsed:.1f}s "
                    f"({len(output)} chars received): {type(stream_exc).__name__} — "
                    f"returning partial output.",
                    flush=True,
                )
                stopped_early = True
            else:
                raise
        finally:
            # Every early `break` above (degeneration, hard cap) leaves the stream's
            # response open with its pooled connection unreturned. Close it
            # explicitly on every exit path (normal completion, break, or
            # exception) instead of relying on GC to eventually finalize it — see
            # notes/isambard-hang-aug15.md. A per-thread client (see the `client`
            # property) means that even if this close() itself blocks, it can only
            # ever block this one thread.
            try:
                stream.close()
            except Exception:
                pass
        # Salvage: if the model produced reasoning but no answer content (GLM-5.2 can
        # end its turn inside the think block — empty `content`, all tokens in
        # reasoning_content), fall back to the reasoning so the pipeline still gets the
        # model's actual work instead of an empty string. Without this a full
        # multi-thousand-token generation is captured as 0 chars (see prompt_logs:
        # design stage completion=4612 tokens but output=0 chars).
        if not output.strip() and reasoning_output.strip():
            if verbose:
                hint = (" (finish_reason=length — reasoning exhausted the token budget; "
                        "raise max_new_tokens or lower the reasoning effort)"
                        if finish_reason == "length" else
                        f" (finish_reason={finish_reason})")
                print(f"\n[OpenAICompatibleBackend] WARNING: empty answer content but "
                      f"{len(reasoning_output)} chars of reasoning_content — the model never "
                      f"emitted a final answer{hint}; using the reasoning as output.", flush=True)
            output = reasoning_output
        if not stopped_early:
            cut = self._check_degeneration(output, start=scan_pos)
            if cut is not None:
                # Not verbose-gated — see isambard-bug.md change 5.
                print(f"\n[OpenAICompatibleBackend] Degenerate output detected — truncating at char {cut}.",
                      flush=True)
                output = output[:cut]
        if verbose:
            print(flush=True)

        latency = time.perf_counter() - t0
        if usage is not None:
            # Not verbose-gated: this is the per-call visibility signal that lets an
            # operator tell "threads are returning" from "threads are stuck" in
            # silent pass@k runs — see isambard-bug.md change 5.
            print(
                f"[OpenAICompatibleBackend] tokens — prompt: {usage.prompt_tokens}, "
                f"completion: {usage.completion_tokens}, total: {usage.total_tokens}, "
                f"latency: {latency:.2f}s",
                flush=True,
            )
            try:
                import wandb
                if wandb.run is not None:
                    wandb.log({
                        "llm/prompt_tokens": usage.prompt_tokens,
                        "llm/completion_tokens": usage.completion_tokens,
                        "llm/total_tokens": usage.total_tokens,
                        "llm/latency_s": latency,
                    })
            except Exception:
                pass

        return output

    def generate_n(self, messages, n=1, max_new_tokens=4096, temperature=1.0,
                   top_p=0.95, repetition_penalty=1.0, do_sample=True, verbose=True):
        # do_sample=False maps to temperature=0 (greedy)
        effective_temp = temperature if do_sample else 0.0

        extra_body = {}
        if repetition_penalty != 1.0:
            extra_body["repetition_penalty"] = repetition_penalty
        extra_body["chat_template_kwargs"] = self._reasoning_template_kwargs()

        import time
        import httpx
        from openai import APIConnectionError
        t0 = time.perf_counter()

        # Read timeout: give the server at least max_new_tokens/4 tok/s * 2 safety margin,
        # minimum 1800s.  Without this, a deadlocked vLLM EngineCore hangs generate_n
        # forever (the streaming generate() already has this guard).
        _read_timeout = max(max_new_tokens / 4.0 * 2, 1800.0)
        _timeout = httpx.Timeout(
            connect=self._CONNECT_TIMEOUT,
            read=_read_timeout,
            write=self._CONNECT_TIMEOUT,
            pool=self._CONNECT_TIMEOUT,
        )

        # Use non-streaming completions when n > 1
        from openai import BadRequestError
        current_max_tokens = max_new_tokens
        response = None
        _MAX_RETRIES = 60          # 60 × 30s = 30 min max wait on transient errors
        _RETRY_SLEEP  = 30.0
        for _attempt in range(_MAX_RETRIES):
            try:
                response = self.client.chat.completions.create(
                    model=self.model_name,
                    messages=messages,
                    max_tokens=current_max_tokens,
                    temperature=effective_temp,
                    top_p=top_p,
                    n=n,
                    stream=False,
                    timeout=_timeout,
                    **({"extra_body": extra_body} if extra_body else {})
                )
                break
            except BadRequestError as exc:
                available = self._parse_context_overflow(str(exc))
                if available is None or available <= 0:
                    raise
                current_max_tokens = max(256, available - 64)
                print(
                    f"[OpenAICompatibleBackend] Context overflow — prompt too long "
                    f"({available} tokens available). Retrying with max_tokens={current_max_tokens}.",
                    flush=True,
                )
            except (APIConnectionError,
                    httpx.ConnectError,
                    httpx.RemoteProtocolError,
                    httpx.ReadTimeout,
                    httpx.TimeoutException) as exc:
                print(
                    f"[OpenAICompatibleBackend] generate_n transient error "
                    f"(attempt {_attempt+1}/{_MAX_RETRIES}): {type(exc).__name__}: {exc}. "
                    f"Retrying in {_RETRY_SLEEP:.0f}s...",
                    flush=True,
                )
                time.sleep(_RETRY_SLEEP)

        if response is None:
            raise RuntimeError("Failed to generate completions due to bad request / context overflow limits.")

        outputs = []
        for choice in response.choices:
            text = choice.message.content or ""
            # Same salvage as streaming generate(): GLM-5.2 can return all tokens in
            # reasoning_content with an empty content field. Fall back to reasoning so
            # the sample isn't silently captured as an empty string.
            if not text.strip():
                _extra = getattr(choice.message, "model_extra", None) or {}
                rc = (getattr(choice.message, "reasoning_content", None)
                      or _extra.get("reasoning_content")
                      or getattr(choice.message, "reasoning", None)
                      or _extra.get("reasoning"))
                if rc and rc.strip():
                    if verbose:
                        print(f"[OpenAICompatibleBackend] generate_n: empty content, "
                              f"using {len(rc)} chars of reasoning_content as output.", flush=True)
                    text = rc
            cut = self._check_degeneration(text)
            if cut is not None:
                # Not verbose-gated — see isambard-bug.md change 5.
                print(f"\n[OpenAICompatibleBackend] Degenerate output detected in choice — truncating at char {cut}.",
                      flush=True)
                text = text[:cut]
            outputs.append(text)
            
        latency = time.perf_counter() - t0
        if verbose:
            print(f"[OpenAICompatibleBackend] generate_n generated {len(outputs)} samples in {latency:.2f}s")
            
        if hasattr(response, "usage") and response.usage is not None:
            try:
                import wandb
                if wandb.run is not None:
                    wandb.log({
                        "llm/prompt_tokens": response.usage.prompt_tokens,
                        "llm/completion_tokens": response.usage.completion_tokens,
                        "llm/total_tokens": response.usage.total_tokens,
                        "llm/latency_s": latency,
                    })
            except Exception:
                pass

        return outputs

    def generate_integer(self, messages, min_val, max_val, max_new_tokens=16):
        """Constrain the model to pick one integer in [min_val, max_val].

        Uses the OpenAI-standard ``response_format`` / json_schema structured-output
        API with a BARE STRING ENUM of the valid choices — the output is exactly one
        choice (e.g. ``"2"``), so it can never truncate and always parses.

        Why not an object schema with a ``reasoning`` field (to keep chain-of-thought)?
        Two dead ends were tried and rejected:
          * The old ``guided_choice`` extra_body param is silently IGNORED by recent
            vLLM (>= ~0.19) → free-form prose that fails int().
          * An object schema {reasoning, winner} truncated before ``winner`` on large
            proposals (blew past 1024 then 4096 tokens), and reordering to put
            ``winner`` first did NOT help because this vLLM's guided JSON does not
            honor property order — the model still emits ``reasoning`` first.
        So this is a pure constrained pick (no CoT). The caller's unconstrained text
        fallback supplies reasoning-based selection if this ever fails. Raises
        ValueError only if no valid choice can be extracted.
        """
        import json as _json
        import re as _re
        choices = [str(i) for i in range(min_val, max_val + 1)]
        schema = {"type": "string", "enum": choices}
        try:
            response = self.client.chat.completions.create(
                model=self.model_name,
                messages=messages,
                max_tokens=max_new_tokens,
                temperature=0.0,
                n=1,
                stream=False,
                response_format={
                    "type": "json_schema",
                    "json_schema": {"name": "choice", "schema": schema},
                },
            )
            text = (response.choices[0].message.content or "").strip()
            m = _re.search(r'-?\d+', text)
            val = int(m.group(0)) if m else int(_json.loads(text))
            if min_val <= val <= max_val:
                return val
            raise ValueError(f"structured output returned out-of-range value: {text!r}")
        except Exception as e:
            raise ValueError(
                f"OpenAICompatibleBackend.generate_integer: structured-output selection failed: {e}"
            ) from e

    def __repr__(self):
        return f"OpenAICompatibleBackend(base_url={self.base_url!r}, model_name={self.model_name!r})"


class VLLMCompletionsBackend:
    """
    Backend for vLLM (or any OpenAI-compatible server) using the raw
    /v1/completions endpoint instead of /v1/chat/completions.

    The chat template is applied client-side with the HuggingFace tokenizer,
    so the prompt sent to the server starts with <|im_start|>user ... exactly
    as the original GoedelProver V2 inference pipeline does.  This avoids the
    default Qwen system-message that vLLM injects when using /v1/chat/completions.
    """

    def __init__(self, base_url="http://localhost:8000/v1",
                 model_name="Goedel-LM/Goedel-Prover-V2-32B",
                 tokenizer_name=None,
                 api_key="EMPTY",
                 reasoning_effort="high"):
        try:
            from openai import OpenAI
        except ImportError:
            raise ImportError(
                "openai package is required for VLLMCompletionsBackend. "
                "Install it with: pip install openai"
            )
        from transformers import AutoTokenizer

        self._OpenAI = OpenAI
        self.base_url = base_url
        self.model_name = model_name
        self.reasoning_effort = reasoning_effort
        self.api_key = api_key
        # One OpenAI client (and httpx connection pool) per thread — see
        # OpenAICompatibleBackend.client for why sharing one client across
        # pass@k's concurrent worker threads is unsafe.
        self._thread_local = threading.local()

        tok_source = tokenizer_name or model_name
        print(f"VLLMCompletionsBackend: loading tokenizer from {tok_source} ...")
        self.tokenizer = AutoTokenizer.from_pretrained(tok_source, trust_remote_code=True)
        if self.tokenizer.chat_template is None:
            raise RuntimeError(
                f"No chat_template found in tokenizer for {tok_source}. "
                "The model may not be instruction-tuned."
            )
        print(f"VLLMCompletionsBackend: connected to {base_url}, model={model_name!r}, reasoning_effort={reasoning_effort!r}")

    @property
    def client(self):
        """A per-thread OpenAI client — see OpenAICompatibleBackend.client."""
        client = getattr(self._thread_local, "client", None)
        if client is None:
            client = self._OpenAI(base_url=self.base_url, api_key=self.api_key)
            self._thread_local.client = client
        return client

    # Delegate degeneration checks to OpenAICompatibleBackend's implementations.
    @staticmethod
    def _check_degeneration(text, start=None):
        return OpenAICompatibleBackend._check_degeneration(text, start=start)

    @staticmethod
    def _parse_context_overflow(error_message):
        return OpenAICompatibleBackend._parse_context_overflow(error_message)

    _STREAM_READ_TIMEOUT = OpenAICompatibleBackend._STREAM_READ_TIMEOUT
    _CONNECT_TIMEOUT     = OpenAICompatibleBackend._CONNECT_TIMEOUT
    _MAX_OUTPUT_CHARS    = OpenAICompatibleBackend._MAX_OUTPUT_CHARS

    def generate(self, messages, max_new_tokens=4096, temperature=1.0,
                 top_p=0.95, repetition_penalty=1.0, do_sample=True, verbose=True):
        import httpx
        import time
        from openai import BadRequestError

        template_kwargs = {}
        if self.reasoning_effort is not None:
            template_kwargs["reasoning_effort"] = self.reasoning_effort
        prompt = self.tokenizer.apply_chat_template(
            messages,
            tokenize=False,
            add_generation_prompt=True,
            **template_kwargs,
        )
        if verbose:
            print(f"[VLLMCompletionsBackend] prompt ({len(prompt)} chars, reasoning_effort={self.reasoning_effort!r}):\n"
                  f"{prompt[:400]}\n...\n{prompt[-100:]}\n---")

        effective_temp = temperature if do_sample else 0.0
        extra_body = {}
        if repetition_penalty != 1.0:
            extra_body["repetition_penalty"] = repetition_penalty

        def _make_kwargs(max_tokens):
            return dict(
                model=self.model_name,
                prompt=prompt,
                max_tokens=max_tokens,
                temperature=effective_temp,
                top_p=top_p,
                stop=["<|im_end|>", "<|endoftext|>"],
                stream=True,
                timeout=httpx.Timeout(
                    connect=self._CONNECT_TIMEOUT,
                    read=self._STREAM_READ_TIMEOUT,
                    write=self._CONNECT_TIMEOUT,
                    pool=self._CONNECT_TIMEOUT,
                ),
                **({"extra_body": extra_body} if extra_body else {}),
            )

        t0 = time.perf_counter()
        current_max_tokens = max_new_tokens
        last_exc = None
        stream = None
        for _ in range(4):
            try:
                stream = self.client.completions.create(**_make_kwargs(current_max_tokens))
                last_exc = None
                break
            except BadRequestError as exc:
                available = self._parse_context_overflow(str(exc))
                if available is None or available <= 0:
                    raise
                current_max_tokens = max(256, available - 512)
                print(
                    f"[VLLMCompletionsBackend] Context overflow — prompt too long "
                    f"({available} tokens available). Retrying with max_tokens={current_max_tokens}.",
                    flush=True,
                )
                last_exc = exc
        if last_exc is not None:
            raise last_exc

        output = ""
        check_every = 80
        chars_since_check = 0
        scan_pos = 500
        stopped_early = False
        try:
            for chunk in stream:
                if chunk.choices and chunk.choices[0].text:
                    delta = chunk.choices[0].text
                    if verbose:
                        print(delta, end="", flush=True)
                    output += delta
                    chars_since_check += len(delta)
                    if len(output) > self._MAX_OUTPUT_CHARS:
                        print(f"[VLLMCompletionsBackend] Output exceeded "
                              f"{self._MAX_OUTPUT_CHARS} chars — truncating.", flush=True)
                        output = output[:self._MAX_OUTPUT_CHARS]
                        stopped_early = True
                        break
                    if chars_since_check >= check_every:
                        chars_since_check = 0
                        cut = self._check_degeneration(output, start=scan_pos)
                        scan_pos = len(output)
                        if cut is not None:
                            # Not verbose-gated — see isambard-bug.md change 5.
                            print(
                                f"\n[VLLMCompletionsBackend] Degenerate output — "
                                f"stopping at char {cut}.",
                                flush=True,
                            )
                            output = output[:cut]
                            stopped_early = True
                            break
        except Exception as stream_exc:
            if isinstance(stream_exc, (httpx.ReadTimeout, httpx.ConnectTimeout,
                                       httpx.TimeoutException,
                                       httpx.RemoteProtocolError)):
                elapsed = time.perf_counter() - t0
                # Not verbose-gated: this is a rare, diagnostic error path — see
                # isambard-bug.md change 5 (pass@k runs with verbose=False were
                # completely silent on the failure path).
                print(
                    f"\n[VLLMCompletionsBackend] Stream interrupted after {elapsed:.1f}s "
                    f"({len(output)} chars received): {type(stream_exc).__name__} — "
                    f"returning partial output.",
                    flush=True,
                )
                stopped_early = True
            else:
                raise
        finally:
            # See the matching finally: in OpenAICompatibleBackend.generate — close
            # the stream on every exit path instead of relying on GC, and rely on
            # the per-thread client so a stuck close() only blocks this thread.
            try:
                stream.close()
            except Exception:
                pass

        if not stopped_early:
            cut = self._check_degeneration(output, start=scan_pos)
            if cut is not None:
                # Not verbose-gated — see isambard-bug.md change 5.
                print(
                    f"\n[VLLMCompletionsBackend] Degenerate output — "
                    f"truncating at char {cut}.",
                    flush=True,
                )
                output = output[:cut]

        if verbose:
            print(flush=True)

        latency = time.perf_counter() - t0
        # Not verbose-gated: this is the per-call visibility signal that lets an
        # operator tell "threads are returning" from "threads are stuck" in
        # silent pass@k runs — see isambard-bug.md change 5.
        print(
            f"[VLLMCompletionsBackend] latency: {latency:.2f}s, "
            f"{len(output)} chars generated",
            flush=True,
        )

        return output

    def __repr__(self):
        return (f"VLLMCompletionsBackend(base_url={self.base_url!r}, "
                f"model_name={self.model_name!r})")


class HumanInputBackend:
    """
    A backend that replaces LLM generation with interactive human input.

    Prints the full prompt to stdout, then reads multiline Lean code from
    stdin until the user types ``END`` on its own line.  If the pasted text
    does not already contain a ```lean block, one is added automatically.

    Useful for debugging the pipeline manually without loading a model.
    """

    @staticmethod
    def _copy_to_clipboard(text: str) -> bool:
        """Try to copy text to the system clipboard. Returns True on success."""
        import subprocess, sys
        if sys.platform == "darwin":
            candidates = [["pbcopy"]]
        else:
            candidates = [["xclip", "-selection", "clipboard"], ["xsel", "--clipboard", "--input"]]
        for cmd in candidates:
            try:
                p = subprocess.run(cmd, input=text.encode(), capture_output=True)
                if p.returncode == 0:
                    return True
            except FileNotFoundError:
                continue
        return False

    def generate(self, messages, max_new_tokens=4096, temperature=1.0,
                 top_p=0.95, repetition_penalty=1.0, do_sample=True, verbose=True):
        prompt_str = "\n\n".join(
            f"[{m['role'].upper()}]: {m['content']}" for m in messages
        )
        print("\n" + "=" * 40)
        print("PROMPT SENT TO LLM:")
        print("=" * 40)
        print(prompt_str)
        print("=" * 40)
        if sys.stdin.isatty() and self._copy_to_clipboard(prompt_str):
            print("(Prompt copied to clipboard.)")
        print("PASTE YOUR LEAN CODE BELOW.")
        print("Type 'END' on a new line and press Enter to finish.")
        print("=" * 40)

        lines = []
        while True:
            try:
                line = input()
            except EOFError:
                break
            if line.strip() == "END":
                break
            lines.append(line)

        user_input = "\n".join(lines)

        # Automatic wrapping: if the user didn't include markdown tags, add them.
        if "```lean" not in user_input:
            user_input = f"```lean4\n{user_input}\n```"

        return user_input

    def __repr__(self):
        return "HumanInputBackend()"


# ═══════════════════════════════════════════════════════════════════════════
# Headless Claude Code backend
# ═══════════════════════════════════════════════════════════════════════════

import json as _json
import os as _os
import shlex as _shlex
import subprocess as _subprocess
import tempfile as _tempfile
import time as _time

# One lock for every HeadlessClaudeBackend instance: the formal and informal
# backends append to the same usage log from pass@k worker threads.
_HEADLESS_LOG_LOCK = threading.Lock()

_LIMIT_PATTERNS = re.compile(
    r"hit your [\w\s]*limit|usage limit|limit reached|resets? at|rate[_ ]limit|\b429\b",
    re.IGNORECASE)
_AUTH_PATTERNS = re.compile(
    r"not logged in|please run /login|authentication|unauthori[sz]ed|\b401\b|invalid api key|"
    r"oauth token (has )?expired",
    re.IGNORECASE)
_CONTEXT_PATTERNS = re.compile(
    r"prompt is too long|context (window|length)|too many tokens|input length",
    re.IGNORECASE)


class ClaudeUsageLimitError(RuntimeError):
    """Subscription session/weekly limit reached and the wait budget is exhausted."""


class ClaudeAuthError(RuntimeError):
    """The claude CLI is not authenticated the way this backend expects."""


class HeadlessBudgetExceeded(SystemExit):
    """The cost reported by the CLI has reached ``max_cost_usd``.

    A SystemExit, so that it ends the run instead of being counted as a failed sample:
    LLMwithLean.llm_inference re-raises SystemExit, and the pass@k helper only catches
    Exception. Checkpoints are written at every newly passed stage, so the run can be
    resumed (with a higher budget) from the latest one.
    """


# Cost reported so far by every headless backend instance of this process (the formal and
# the informal instance share one budget). Guarded by _HEADLESS_LOG_LOCK.
_HEADLESS_SPEND = {"usd": 0.0}


class HeadlessClaudeBackend:
    """Calls the Claude Code CLI non-interactively (``claude -p``), one fresh call per
    model response, replacing the HumanInputBackend + interactive-session workflow.

    Design choices (each one deliberate; see the constructor arguments to change them):

    * **Same prompt text as human mode.** Messages are flattened exactly as
      HumanInputBackend prints them, so the agent sees what the interactive session saw
      (minus the "PASTE YOUR LEAN CODE" instructions).
    * **Plain completion, no agent powers.** ``--tools ""`` removes every built-in tool,
      ``--safe-mode`` stops CLAUDE.md, auto memory, skills, plugins, hooks and MCP servers
      from loading, and the call runs in an empty scratch directory. The driver does all
      Lean checking through kimina, so the model never needs tools — and it cannot read
      the repo, earlier runs or checkpoints.
    * **Fresh context per call** (``--no-session-persistence``): no state carries between
      stages except what the driver puts in the prompt.
    * **Subscription billing only** (``auth="subscription"``): ANTHROPIC_API_KEY and
      ANTHROPIC_AUTH_TOKEN are removed from the child environment, because the CLI prefers
      an API key over a subscription login when one is set.
    * **Sampling knobs are ignored.** The CLI exposes no temperature / top_p /
      repetition_penalty / max_tokens; they are accepted for interface compatibility only.
      ``__repr__`` (which LLMwithLean logs to wandb as ``llm_model``) says so.
    * **Per-call usage log** (JSONL): tokens, client-side list-price cost estimate,
      duration, session id.

    Error handling:
      - prompt too long  -> exception containing "context_length_exceeded", which
        LLMwithLean.llm_inference turns into a failed generation instead of a crash;
      - timeout          -> returns an "Error: ..." string (no lean block, so the pipeline
        records an extraction failure and retries / backtracks as for a bad sample);
      - usage limit      -> on the main thread, sleeps and retries up to ``limit_wait_hours``
        (k=1 runs survive a 5-hour session reset); in pass@k worker threads it raises,
        because those threads are abandoned after llm_lean._LLM_FUTURE_TIMEOUT anyway;
      - auth failure     -> raises immediately;
      - anything else    -> up to ``max_retries`` retries with backoff, then raises.
    """

    # LLMwithLean treats this backend's context window as unbounded (as for the human
    # backend): Claude's window is far larger than the vLLM-sized --max-model-len
    # defaults, and the human-mode runs had no prompt-length guards either.
    unbounded_context = True

    _EFFORT_MAP = {"none": None, "low": "low", "medium": "medium", "high": "high",
                   "xhigh": "xhigh", "max": "max"}

    def __init__(self, model_name, effort="high", role="formal",
                 claude_bin=None, timeout_s=1700.0, extra_args=None,
                 safe_mode=True, auth="subscription", usage_log=None,
                 max_retries=3, limit_wait_hours=6.0, limit_poll_minutes=10.0,
                 work_dir=None, max_cost_usd=None):
        if effort not in self._EFFORT_MAP:
            raise ValueError(f"unknown effort {effort!r}; expected one of {list(self._EFFORT_MAP)}")
        if auth not in ("subscription", "inherit"):
            raise ValueError("auth must be 'subscription' or 'inherit'")
        self.model_name = model_name
        self.effort = self._EFFORT_MAP[effort]
        if effort == "none":
            print("[headless] effort 'none' requested: omitting --effort. Note that Opus 5.5, "
                  "Sonnet 5.5, Haiku 5.5 and the Fable models always think, so this does NOT "
                  "disable thinking — it only leaves the CLI's default effort in place.", flush=True)
        self.role = role
        self.claude_bin = claude_bin or _os.environ.get("CLAUDE_BIN", "claude")
        # Default stays below llm_lean._LLM_FUTURE_TIMEOUT (1800 s) so that, in pass@k
        # runs, the subprocess is killed before its thread would be abandoned.
        self.timeout_s = float(timeout_s)
        self.extra_args = list(extra_args or [])
        self.safe_mode = safe_mode
        self.auth = auth
        self.max_retries = int(max_retries)
        self.limit_wait_s = float(limit_wait_hours) * 3600.0
        self.limit_poll_s = float(limit_poll_minutes) * 60.0
        self.work_dir = work_dir or _tempfile.mkdtemp(prefix="pipeline_headless_")
        self.usage_log = usage_log or _os.environ.get("HEADLESS_USAGE_LOG") or _os.path.join(
            "results", f"headless_usage_{_time.strftime('%Y%m%d-%H%M%S')}_{_os.getpid()}.jsonl")
        _os.makedirs(_os.path.dirname(_os.path.abspath(self.usage_log)), exist_ok=True)
        self.totals = {"calls": 0, "errors": 0, "input_tokens": 0, "output_tokens": 0,
                       "cache_read_input_tokens": 0, "cache_creation_input_tokens": 0,
                       "total_cost_usd": 0.0, "seconds": 0.0}
        self._init_budget(max_cost_usd)
        print(f"[headless] {self!r}\n[headless] usage log: {self.usage_log}\n"
              f"[headless] scratch dir: {self.work_dir}", flush=True)

    # ── budget and end-of-run summary ───────────────────────────────────────
    def _init_budget(self, max_cost_usd):
        """Set the cost budget and print this instance's totals when the process exits."""
        self.max_cost_usd = float(max_cost_usd) if max_cost_usd else None
        import atexit
        atexit.register(self._print_totals)

    def _print_totals(self):
        t = self.totals
        if not t["calls"]:
            return
        print(f"[headless] {self.role} totals: {t['calls']} calls ({t['errors']} failed), "
              f"{t['output_tokens']:,} output tokens, {t['input_tokens']:,} input tokens "
              f"(+{t['cache_creation_input_tokens']:,} cache writes, "
              f"{t['cache_read_input_tokens']:,} cache reads), "
              f"reported cost ${t['total_cost_usd']:.2f}, {t['seconds'] / 60:.0f} min in calls. "
              f"Per-call records: {self.usage_log}", flush=True)

    def _check_budget(self):
        """Stop the run once the cost reported so far has reached the budget.

        Checked before each call, so the budget can be overshot by the cost of the calls
        in flight. The figure is the one the CLI reports (a list-price estimate for
        ``claude``; whatever the provider reports, possibly nothing, for other agents).
        """
        if self.max_cost_usd is None:
            return
        with _HEADLESS_LOG_LOCK:
            spent = _HEADLESS_SPEND["usd"]
        if spent >= self.max_cost_usd:
            msg = (f"[headless] reported cost ${spent:.2f} has reached the budget of "
                   f"${self.max_cost_usd:.2f}; stopping. Resume from the latest checkpoint "
                   f"with a higher budget to continue.")
            raise HeadlessBudgetExceeded(msg)   # the interpreter prints msg when it exits

    # ── command construction ────────────────────────────────────────────────
    @staticmethod
    def _flatten_messages(messages):
        # Identical to HumanInputBackend.generate, so prompts match the human-mode runs.
        return "\n\n".join(f"[{m['role'].upper()}]: {m['content']}" for m in messages)

    def _base_cmd(self):
        cmd = [self.claude_bin, "-p", "--output-format", "json",
               "--model", self.model_name,
               "--tools", "",
               "--no-session-persistence"]
        if self.effort:
            cmd += ["--effort", self.effort]
        if self.safe_mode:
            cmd += ["--safe-mode"]
        return cmd + self.extra_args

    def _child_env(self):
        env = dict(_os.environ)
        if self.auth == "subscription":
            # With either variable set, the CLI bills the API instead of the subscription.
            env.pop("ANTHROPIC_API_KEY", None)
            env.pop("ANTHROPIC_AUTH_TOKEN", None)
        # In case the driver itself was launched from inside a Claude Code session.
        env.pop("CLAUDECODE", None)
        return env

    # ── one subprocess call ─────────────────────────────────────────────────
    def _run_once(self, prompt, extra=()):
        """Return (payload_dict_or_None, error_text_or_None, seconds). Never raises on CLI errors."""
        cmd = self._base_cmd() + list(extra)
        t0 = _time.time()
        try:
            proc = _subprocess.Popen(cmd, stdin=_subprocess.PIPE, stdout=_subprocess.PIPE,
                                     stderr=_subprocess.PIPE, cwd=self.work_dir,
                                     env=self._child_env(), text=True,
                                     start_new_session=True)  # own process group, see kill below
        except FileNotFoundError:
            raise FileNotFoundError(
                f"claude binary not found: {self.claude_bin!r}. Put it on PATH (a shell alias is "
                f"not visible to subprocesses) or pass --claude-bin / set CLAUDE_BIN.")
        try:
            out, err = proc.communicate(input=prompt, timeout=self.timeout_s)
        except _subprocess.TimeoutExpired:
            try:
                _os.killpg(proc.pid, 9)   # kill claude and anything it spawned
            except ProcessLookupError:
                pass
            proc.communicate()
            return None, f"TIMEOUT after {self.timeout_s:.0f}s", _time.time() - t0
        secs = _time.time() - t0
        payload = None
        try:
            payload = _json.loads(out) if out.strip() else None
        except _json.JSONDecodeError:
            payload = None
        if isinstance(payload, list):          # defensive: take the final result event
            payload = next((e for e in reversed(payload)
                            if isinstance(e, dict) and e.get("type") == "result"), None)
        if proc.returncode != 0 or payload is None or payload.get("is_error"):
            msg = ""
            if isinstance(payload, dict):
                msg = str(payload.get("result") or payload.get("error") or payload.get("subtype") or "")
            msg = (msg + "\n" + (err or "") + ("" if payload else "\n" + (out or "")[-2000:])).strip()
            return payload, msg or f"claude exited with status {proc.returncode}", secs
        return payload, None, secs

    def _call(self, prompt, extra=(), kind="generate"):
        """Run a call with retries / limit waits. Returns (payload, error_string_or_None)."""
        attempt, waited = 0, 0.0
        on_main = threading.current_thread() is threading.main_thread()
        while True:
            self._check_budget()
            payload, err, secs = self._run_once(prompt, extra)
            self._log(kind, prompt, payload, err, secs, attempt)
            if err is None:
                return payload, None
            if err.startswith("TIMEOUT"):
                return None, err
            if _CONTEXT_PATTERNS.search(err):
                raise RuntimeError(f"context_length_exceeded (claude CLI): {err[:500]}")
            if _AUTH_PATTERNS.search(err):
                raise ClaudeAuthError(
                    f"claude CLI authentication failed: {err[:500]}\n"
                    f"Check with `{self.claude_bin} auth status`; auth={self.auth!r}.")
            if _LIMIT_PATTERNS.search(err):
                if on_main and waited + self.limit_poll_s <= self.limit_wait_s:
                    print(f"[headless] usage limit hit ({err[:200]!r}); sleeping "
                          f"{self.limit_poll_s/60:.0f} min (waited {waited/3600:.1f}h of "
                          f"{self.limit_wait_s/3600:.1f}h)", flush=True)
                    _time.sleep(self.limit_poll_s)
                    waited += self.limit_poll_s
                    continue
                raise ClaudeUsageLimitError(
                    f"claude usage limit: {err[:500]} (waited {waited/3600:.1f}h; resume from the "
                    f"latest checkpoint with RESUME=... once it resets)")
            attempt += 1
            if attempt > self.max_retries:
                raise RuntimeError(f"claude CLI failed after {self.max_retries} retries: {err[:1000]}")
            delay = 30 * 2 ** (attempt - 1)
            print(f"[headless] call failed ({err[:200]!r}); retry {attempt}/{self.max_retries} "
                  f"in {delay}s", flush=True)
            _time.sleep(delay)

    # ── usage accounting ────────────────────────────────────────────────────
    def _log(self, kind, prompt, payload, err, secs, attempt):
        usage = (payload or {}).get("usage") or {}
        cost = (payload or {}).get("total_cost_usd")
        rec = {
            "ts": _time.strftime("%Y-%m-%dT%H:%M:%S"), "role": self.role, "kind": kind,
            "model": self.model_name, "effort": self.effort, "attempt": attempt,
            "ok": err is None, "error": (err or "")[:500] or None, "seconds": round(secs, 2),
            "prompt_chars": len(prompt),
            "response_chars": len((payload or {}).get("result") or ""),
            "total_cost_usd": cost, "usage": usage,
            # modelUsage includes subagent tokens; `usage` may not.
            "modelUsage": (payload or {}).get("modelUsage"),
            "num_turns": (payload or {}).get("num_turns"),
            "session_id": (payload or {}).get("session_id"),
        }
        with _HEADLESS_LOG_LOCK:
            with open(self.usage_log, "a", encoding="utf-8") as fh:
                fh.write(_json.dumps(rec) + "\n")
            t = self.totals
            t["calls"] += 1
            t["errors"] += err is not None
            t["seconds"] += secs
            t["total_cost_usd"] += float(cost or 0.0)
            _HEADLESS_SPEND["usd"] += float(cost or 0.0)
            for key in ("input_tokens", "output_tokens",
                        "cache_read_input_tokens", "cache_creation_input_tokens"):
                t[key] += int(usage.get(key) or 0)
            try:  # summary only — no wandb.log, so the pipeline's step axis is untouched
                import wandb
                if wandb.run is not None:
                    for key, val in t.items():
                        wandb.run.summary[f"headless_{self.role}/{key}"] = val
            except Exception:
                pass

    # ── backend interface used by LLMwithLean ───────────────────────────────
    def generate(self, messages, max_new_tokens=4096, temperature=1.0,
                 top_p=0.95, repetition_penalty=1.0, do_sample=True, verbose=True):
        # max_new_tokens / temperature / top_p / repetition_penalty / do_sample: no CLI equivalent.
        prompt = self._flatten_messages(messages)
        if verbose:
            print(f"[headless] {self.role}: claude -p ({self.model_name}, effort={self.effort}), "
                  f"prompt {len(prompt)} chars", flush=True)
        payload, err = self._call(prompt, kind="generate")
        if err is not None:
            print(f"[headless] {err} — returning an error string (counts as a failed sample)",
                  flush=True)
            return f"Error: headless claude call failed: {err}"
        text = payload.get("result") or ""
        if verbose:
            print(f"[headless] done: {len(text)} chars, "
                  f"cost≈${float(payload.get('total_cost_usd') or 0):.3f} (list-price estimate)",
                  flush=True)
        return text

    def generate_integer(self, messages, min_val, max_val, max_new_tokens=200):
        """Structured-output analogue of AnthropicBackend.generate_integer (via --json-schema)."""
        schema = {"type": "object",
                  "properties": {"solution_number": {"type": "integer",
                                                     "minimum": min_val, "maximum": max_val}},
                  "required": ["solution_number"]}
        payload, err = self._call(self._flatten_messages(messages),
                                  extra=["--json-schema", _json.dumps(schema)], kind="select")
        if err is not None:
            raise ValueError(f"HeadlessClaudeBackend.generate_integer: {err}")
        val = (payload.get("structured_output") or {}).get("solution_number")
        if isinstance(val, int) and min_val <= val <= max_val:
            return val
        raise ValueError(f"HeadlessClaudeBackend.generate_integer: no integer in "
                         f"[{min_val}, {max_val}] in structured output {payload.get('structured_output')!r}")

    def __repr__(self):
        return (f"HeadlessClaudeBackend(model={self.model_name!r}, effort={self.effort!r}, "
                f"role={self.role!r}, tools=none, safe_mode={self.safe_mode}, auth={self.auth!r}, "
                f"fresh_context=True, sampling_params=ignored)")


# ═══════════════════════════════════════════════════════════════════════════
# Headless-library backend (any agent CLI the `headless` tool supports)
# ═══════════════════════════════════════════════════════════════════════════

class HeadlessAgentBackend(HeadlessClaudeBackend):
    """Same execution model as HeadlessClaudeBackend — one fresh, tool-light CLI call per
    model response — but routed through Robert Lange's `headless` tool instead of a hand-built
    ``claude -p`` command line.

    Install (both halves are needed; the Python package is a wrapper, the CLI is the engine)::

        npm install -g @roberttlange/headless     # needs Node 22+
        pip install headless-cli

    headless normalises prompt / model / reasoning-effort / work-dir / output across
    ``antigravity, claude, codex, cursor, gemini, opencode, pi`` and ACP agents, so this
    backend reaches **pi**, and through pi the ``openmathmodel`` providers::

        --backend headless-lib --headless-agent pi --model openmathmodel/z-ai/glm-5.3

    Model strings are ``provider/model`` and headless splits on the FIRST slash, so an
    openmathmodel id that already contains one (``z-ai/glm-5.3``) must be written in full
    as ``openmathmodel/z-ai/glm-5.3``. Alternatively set PI_CODING_AGENT_PROVIDER.

    Differences from HeadlessClaudeBackend that matter for experiment design:

    * **Tools cannot be switched off.** headless always passes pi a tool list: the default
      is ``read,bash,edit,write``; ``allow="read-only"`` (the default here) narrows it to
      ``read,grep,find,ls``. There is no ``--tools ""`` equivalent, so unlike the claude
      path the model is a real agent, not a plain completion engine. It still runs in an
      empty scratch dir, so there is nothing of the repo to read — but the tool schemas do
      sit in its context (measured: ~1.3k input tokens vs ~0.4k for bare pi).
    * **Effort tops out at xhigh.** headless normalises to low|medium|high|xhigh, so
      ``max`` is mapped down to ``xhigh`` rather than being passed through.
    * **No structured output.** pi has no ``--json-schema``, so ``generate_integer``
      parses an integer out of the text reply instead (see below).
    * **Cost is whatever the provider reports.** headless marks each usage record
      ``native-reported`` or ``api-list-price-estimate``; both are logged.
    """

    # headless' normalised effort levels: no "max", and "none" means "don't pass the flag".
    _EFFORT_MAP = {"none": None, "low": "low", "medium": "medium",
                   "high": "high", "xhigh": "xhigh", "max": "xhigh"}

    def __init__(self, model_name, effort="high", role="formal", agent="pi",
                 allow="read-only", binary=None, timeout_s=1700.0, usage_log=None,
                 max_retries=3, limit_wait_hours=6.0, limit_poll_minutes=10.0,
                 work_dir=None, max_cost_usd=None):
        try:
            from headless_cli import Headless
        except ImportError as exc:                      # pragma: no cover - env-dependent
            raise ImportError(
                "--backend headless-lib needs the headless SDK and CLI:\n"
                "    npm install -g @roberttlange/headless   (Node 22+)\n"
                "    pip install headless-cli") from exc
        if effort not in self._EFFORT_MAP:
            raise ValueError(f"unknown effort {effort!r}; expected one of {list(self._EFFORT_MAP)}")
        if allow not in (None, "read-only", "yolo"):
            raise ValueError("allow must be None, 'read-only' or 'yolo'")
        if effort == "max":
            print("[headless-lib] effort 'max' is not a headless level; using 'xhigh'.", flush=True)

        self.model_name = model_name
        self.effort = self._EFFORT_MAP[effort]
        self.role = role
        self.agent = agent
        self.allow = allow
        self.binary = binary or _os.environ.get("HEADLESS_CLI_BIN") or _os.environ.get("HEADLESS_BIN")
        self._client = Headless(binary=self.binary) if self.binary else Headless()
        self.timeout_s = float(timeout_s)
        self.max_retries = int(max_retries)
        self.limit_wait_s = float(limit_wait_hours) * 3600.0
        self.limit_poll_s = float(limit_poll_minutes) * 60.0
        self.work_dir = work_dir or _tempfile.mkdtemp(prefix="pipeline_headless_")
        # Inherited _call() mentions this in its auth-error message.
        self.claude_bin = f"headless {agent}"
        self.auth = "inherit"
        self.safe_mode = False

        self.usage_log = usage_log or _os.environ.get("HEADLESS_USAGE_LOG") or _os.path.join(
            "results", f"headless_usage_{_time.strftime('%Y%m%d-%H%M%S')}_{_os.getpid()}.jsonl")
        _os.makedirs(_os.path.dirname(_os.path.abspath(self.usage_log)), exist_ok=True)
        self.totals = {"calls": 0, "errors": 0, "input_tokens": 0, "output_tokens": 0,
                       "cache_read_input_tokens": 0, "cache_creation_input_tokens": 0,
                       "total_cost_usd": 0.0, "seconds": 0.0}
        self._init_budget(max_cost_usd)
        print(f"[headless-lib] {self!r}\n[headless-lib] usage log: {self.usage_log}\n"
              f"[headless-lib] scratch dir: {self.work_dir}", flush=True)

    # ── one headless run ────────────────────────────────────────────────────
    @staticmethod
    def _usage_get(usage, key, default=0):
        if usage is None:
            return default
        if isinstance(usage, dict):
            return usage.get(key, default)
        return getattr(usage, key, default)

    def _run_once(self, prompt, extra=()):
        """Return (claude-shaped payload | None, error | None, seconds).

        ``extra`` is accepted for signature compatibility with the parent and ignored:
        headless validates its own options and has no raw pass-through for agent flags.
        """
        t0 = _time.time()
        kwargs = dict(prompt=prompt, model=self.model_name, work_dir=self.work_dir,
                      usage=True, timeout_seconds=int(self.timeout_s),
                      # Let the CLI's own --timeout fire first; this is the hard backstop.
                      process_timeout_seconds=self.timeout_s + 120.0,
                      check=True)
        if self.effort:
            kwargs["reasoning_effort"] = self.effort
        if self.allow:
            kwargs["allow"] = self.allow
        try:
            res = self._client.run(self.agent, **kwargs)
        except _subprocess.TimeoutExpired:
            return None, f"TIMEOUT after {self.timeout_s:.0f}s", _time.time() - t0
        except Exception as exc:        # HeadlessError / HeadlessNotFoundError / version errors
            return None, f"{type(exc).__name__}: {exc}"[:4000], _time.time() - t0
        secs = _time.time() - t0

        text = res.final_message or ""
        usage = res.usage
        cost = self._usage_get(usage, "cost", None)
        if isinstance(cost, dict):
            cost = cost.get("total")
        elif cost is not None and not isinstance(cost, (int, float)):
            cost = getattr(cost, "total", None)
        payload = {
            "type": "result",
            "result": text,
            "usage": {"input_tokens": self._usage_get(usage, "inputTokens"),
                      "output_tokens": self._usage_get(usage, "outputTokens"),
                      "cache_read_input_tokens": self._usage_get(usage, "cacheReadTokens"),
                      "cache_creation_input_tokens": self._usage_get(usage, "cacheWriteTokens")},
            "total_cost_usd": cost,
            "session_id": res.native_session_id,
            "num_turns": 1,
            # headless-specific provenance, kept so the usage log says whether the cost
            # column is a real provider figure or a models.dev list-price estimate.
            "modelUsage": {"agent": res.agent, "provider": res.provider, "model": res.model,
                           "usageStatus": self._usage_get(usage, "usageStatus", None),
                           "costBasis": self._usage_get(usage, "costBasis", None)},
        }
        if not text.strip():
            # headless treats an empty final message from pi as success; for this pipeline
            # it is a dead sample, so make it an error and let _call() retry.
            return payload, "headless returned an empty final message", secs
        return payload, None, secs

    # ── backend interface used by LLMwithLean ───────────────────────────────
    def generate(self, messages, max_new_tokens=4096, temperature=1.0,
                 top_p=0.95, repetition_penalty=1.0, do_sample=True, verbose=True):
        prompt = self._flatten_messages(messages)
        if verbose:
            print(f"[headless-lib] {self.role}: headless {self.agent} "
                  f"({self.model_name}, effort={self.effort}, allow={self.allow}), "
                  f"prompt {len(prompt)} chars", flush=True)
        payload, err = self._call(prompt, kind="generate")
        if err is not None:
            print(f"[headless-lib] {err} — returning an error string (counts as a failed sample)",
                  flush=True)
            return f"Error: headless {self.agent} call failed: {err}"
        text = payload.get("result") or ""
        if verbose:
            print(f"[headless-lib] done: {len(text)} chars, "
                  f"cost≈${float(payload.get('total_cost_usd') or 0):.3f}", flush=True)
        return text

    def generate_integer(self, messages, min_val, max_val, max_new_tokens=200):
        """Text-parsed analogue of the parent's --json-schema call.

        headless exposes no structured-output option and pi has no --json-schema, so the
        instruction is appended to the prompt and the reply is parsed. The LAST integer in
        range wins, which tolerates a model that reasons in prose before answering.
        """
        msgs = list(messages) + [{
            "role": "user",
            "content": (f"Answer with a single integer between {min_val} and {max_val} "
                        f"inclusive, and nothing else.")}]
        payload, err = self._call(self._flatten_messages(msgs), kind="select")
        if err is not None:
            raise ValueError(f"HeadlessAgentBackend.generate_integer: {err}")
        text = payload.get("result") or ""
        candidates = [int(m) for m in re.findall(r"-?\d+", text)
                      if min_val <= int(m) <= max_val]
        if candidates:
            return candidates[-1]
        raise ValueError(f"HeadlessAgentBackend.generate_integer: no integer in "
                         f"[{min_val}, {max_val}] in reply {text[:200]!r}")

    def __repr__(self):
        return (f"HeadlessAgentBackend(agent={self.agent!r}, model={self.model_name!r}, "
                f"effort={self.effort!r}, role={self.role!r}, allow={self.allow!r}, "
                f"fresh_context=True, sampling_params=ignored)")
