# syntax=docker/dockerfile:1
#
# AlgLeaner: image with everything built: Lean v4.9.0-rc1, Mathlib and the Lean REPL at the revisions
# pinned in lean/lakefile.lean, the Leanec4 library, kimina-lean-server and the Python driver.
#
#   docker build -t algleaner .
#   docker run --rm algleaner          # smoke test: no model is called
#
# The Claude Code CLI, which the default backend (BACKEND=headless) calls, is third-party
# software and is only installed on request:
#
#   docker build --build-arg WITH_CLAUDE_CLI=1 -t algleaner .
#
# See "Docker" in README.md for tested disk/memory use and running the pipeline.
# No credentials are stored in the image.
FROM python:3.13-slim-bookworm

LABEL org.opencontainers.image.title="AlgLeaner" \
    org.opencontainers.image.version="0.1.0" \
    org.opencontainers.image.source="https://github.com/algleaner/algleaner" \
    org.opencontainers.image.licenses="Apache-2.0 AND MIT"

ENV DEBIAN_FRONTEND=noninteractive \
    LANG=C.UTF-8 \
    PYTHONUNBUFFERED=1

RUN apt-get update \
    && apt-get install -y --no-install-recommends \
        ca-certificates curl git lsof procps xz-utils zstd \
    && rm -rf /var/lib/apt/lists/*

# Everything below runs as an unprivileged user.
RUN useradd --create-home --uid 1000 --shell /bin/bash runner
USER runner
ENV HOME=/home/runner
ENV PATH=${HOME}/.elan/bin:${HOME}/.local/bin:${PATH}
WORKDIR ${HOME}/app

# Lean toolchain, via elan. The version is the one named in lean/lean-toolchain.
COPY --chown=runner:runner lean/lean-toolchain lean/lean-toolchain
RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
        | sh -s -- -y --default-toolchain "$(cat lean/lean-toolchain)"

# Lean project: Mathlib (pre-built cache) and the REPL at the pinned revisions, the REPL
# patch, the Leanec4 library and the list_decls tool. Only the files this step needs are
# copied here, so that editing a pipeline file or a problem card does not repeat it.
COPY --chown=runner:runner lean/lakefile.lean lean/lake-manifest.json lean/patch-repl.sh lean/Leanec4.lean lean/
COPY --chown=runner:runner lean/Leanec4/ lean/Leanec4/
COPY --chown=runner:runner scripts/setup_lean.sh scripts/setup_lean.sh
RUN scripts/setup_lean.sh

# Python driver and kimina-lean-server (cloned at the pinned commit and patched).
COPY --chown=runner:runner requirements.txt requirements.txt
COPY --chown=runner:runner scripts/setup_kimina.sh scripts/setup_kimina.sh
COPY --chown=runner:runner third_party/kimina-split-keep-mathlib-imports.patch third_party/
RUN python3 -m venv .venv \
    && .venv/bin/pip install --no-cache-dir -r requirements.txt \
    && scripts/setup_kimina.sh

# The rest of the repository.
COPY --chown=runner:runner . .

# Claude Code CLI, used by the default backend (BACKEND=headless). Only with
# --build-arg WITH_CLAUDE_CLI=1, so that the image without it contains nothing but this
# repository and open-source software. The CLI is given ANTHROPIC_API_KEY when the container
# is started; nothing is stored in the image. This step comes last, so that both variants of
# the image share every layer above.
ARG WITH_CLAUDE_CLI=0
RUN if [ "${WITH_CLAUDE_CLI}" = "1" ]; then curl -fsSL https://claude.ai/install.sh | bash; fi

# Run outputs. Mount host directories here to keep them (see README.md).
RUN mkdir -p results checkpoints logs
VOLUME ["/home/runner/app/results", "/home/runner/app/checkpoints"]

CMD ["scripts/smoke_test.sh"]
