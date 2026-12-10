# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

def luby_generator(unit=1):
    """
    Infinite generator for the Luby restart sequence.
    Sequence: 1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8...
    
    :param unit: The base time unit (e.g., 1 second, 0.5s)
    """
    i = 1
    while True:
        # We need to find the value for the i-th element.
        # We use a temporary variable 'seq_idx' to reduce 'i' down 
        # to the base case based on the recursive structure: S_k = (S_{k-1}, S_{k-1}, 2^{k-1})
        
        seq_idx = i
        # Find the exponent 'k' such that 2^k - 1 >= seq_idx
        # This determines the size of the sequence chunk we are currently inside.
        k = seq_idx.bit_length()
        
        while True:
            # The length of the sequence chunk at this power k is 2^k - 1
            # The 'peak' value is at the very end of this chunk.
            peak_index = (1 << k) - 1
            
            if seq_idx == peak_index:
                # We hit the peak of this structure
                yield (1 << (k - 1)) * unit
                break
            
            # If we are not at the peak, we are in one of the two S_{k-1} sub-sequences.
            # The midpoint divides the first S_{k-1} from the second S_{k-1}.
            # Length of S_{k-1} is 2^(k-1) - 1.
            mid_boundary = (1 << (k - 1)) - 1
            
            # If we are in the second half, map the index back to the first half.
            if seq_idx > mid_boundary:
                seq_idx -= mid_boundary
            
            # Descend to the smaller structure
            k -= 1
            
        i += 1