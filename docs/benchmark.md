# Benchmark

<!-- results -->

Measured on arm64 Darwin 25.5.0, best of 10 runs, wall-clock seconds, with 1 worker and with 8.

| spec | distinct states | TLC | Manyan | speedup | TLC (8) | Manyan (8) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.20 | 0.34 | 6.4x | 0.96 | 0.09 | 11.2x |
| counters | 823543 | 3.56 | 0.66 | 5.4x | 2.65 | 0.22 | 12.3x |
| liveness | 38880 | 4.32 | 0.16 | 26.6x | 2.93 | 0.11 | 27.8x |
| log | 31501 | 0.65 | 0.05 | 14.5x | 0.58 | 0.03 | 21.7x |
| mutex | 11365 | 0.45 | 0.02 | 19.5x | 0.45 | 0.02 | 22.8x |
| partition | 21147 | 0.91 | 0.16 | 5.8x | 0.67 | 0.06 | 11.7x |
| queue | 183680 | 0.95 | 0.12 | 8.2x | 0.82 | 0.05 | 15.3x |
| recursion | 78125 | 1.21 | 0.22 | 5.4x | 0.83 | 0.07 | 11.9x |
| refinement | 30618 | 0.64 | 0.04 | 15.7x | 0.55 | 0.02 | 24.9x |
| symmetry | 21123 | 1.22 | 0.19 | 6.4x | 0.68 | 0.05 | 12.5x |
