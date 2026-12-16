# Benchmark

<!-- results -->

Measured on arm64 Darwin 25.5.0, best of 10 runs, wall-clock seconds, with 1 worker and with 8.

| spec | distinct states | TLC | Manyan | speedup | TLC (8) | Manyan (8) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.32 | 0.35 | 6.7x | 1.01 | 0.09 | 11.0x |
| counters | 823543 | 3.82 | 0.67 | 5.7x | 2.81 | 0.21 | 13.1x |
| liveness | 38880 | 4.63 | 0.17 | 26.6x | 3.21 | 0.10 | 30.9x |
| log | 31501 | 0.68 | 0.05 | 14.2x | 0.62 | 0.03 | 22.2x |
| mutex | 11365 | 0.48 | 0.02 | 20.7x | 0.44 | 0.02 | 23.9x |
| partition | 21147 | 0.96 | 0.17 | 5.7x | 0.74 | 0.06 | 12.1x |
| queue | 183680 | 1.01 | 0.13 | 8.0x | 0.85 | 0.06 | 15.2x |
| recursion | 78125 | 1.33 | 0.23 | 5.8x | 0.86 | 0.07 | 11.9x |
| refinement | 30618 | 0.67 | 0.04 | 15.2x | 0.57 | 0.02 | 24.7x |
| symmetry | 21123 | 1.30 | 0.20 | 6.6x | 0.78 | 0.06 | 13.3x |
