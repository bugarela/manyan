# Benchmark

<!-- results -->

Measured on arm64 Darwin 25.5.0, best of 10 runs, wall-clock seconds, with 1 worker and with 8.

| spec | distinct states | TLC | Manyan | speedup | TLC (8) | Manyan (8) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.19 | 0.34 | 6.4x | 0.93 | 0.09 | 10.9x |
| counters | 823543 | 3.46 | 0.66 | 5.2x | 2.82 | 0.21 | 13.1x |
| liveness | 38880 | 4.24 | 0.16 | 26.1x | 3.18 | 0.11 | 27.8x |
| log | 31501 | 0.74 | 0.05 | 15.0x | 0.65 | 0.03 | 23.7x |
| mutex | 11365 | 0.53 | 0.02 | 21.4x | 0.50 | 0.02 | 25.6x |
| partition | 21147 | 1.00 | 0.16 | 6.3x | 0.78 | 0.06 | 13.3x |
| queue | 183680 | 1.03 | 0.12 | 8.9x | 0.94 | 0.05 | 17.4x |
| recursion | 78125 | 1.24 | 0.22 | 5.7x | 0.90 | 0.07 | 12.9x |
| refinement | 30618 | 0.71 | 0.04 | 16.1x | 0.59 | 0.02 | 25.1x |
| symmetry | 21123 | 1.27 | 0.19 | 6.8x | 0.76 | 0.06 | 13.8x |
