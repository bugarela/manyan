# Benchmark

<!-- results -->

Measured on arm64 Darwin 25.5.0, best of 10 runs, wall-clock seconds, with 1 worker and with 8.

| spec | distinct states | TLC | Manyan | speedup | TLC (8) | Manyan (8) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.26 | 0.35 | 6.5x | 1.01 | 0.09 | 11.2x |
| counters | 823543 | 3.73 | 0.92 | 4.1x | 2.88 | 0.34 | 8.4x |
| liveness | 38880 | 5.43 | 0.18 | 30.9x | 3.82 | 0.13 | 29.3x |
| log | 31501 | 0.88 | 0.06 | 15.6x | 0.80 | 0.03 | 24.4x |
| mutex | 11365 | 0.59 | 0.03 | 21.0x | 0.59 | 0.02 | 26.6x |
| partition | 21147 | 1.15 | 0.17 | 6.6x | 0.96 | 0.07 | 14.6x |
| queue | 183680 | 1.23 | 0.13 | 9.4x | 1.17 | 0.06 | 18.9x |
| recursion | 78125 | 1.38 | 0.25 | 5.6x | 1.07 | 0.09 | 11.7x |
| refinement | 30618 | 0.83 | 0.05 | 17.5x | 0.76 | 0.03 | 30.6x |
| symmetry | 21123 | 1.45 | 0.21 | 6.9x | 0.99 | 0.07 | 15.0x |
