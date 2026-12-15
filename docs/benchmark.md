# Benchmark

<!-- results -->

Measured on arm64 Darwin 25.5.0, best of 10 runs, wall-clock seconds, with 1 worker and with 8.

| spec | distinct states | TLC | Manyan | speedup | TLC (8) | Manyan (8) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.17 | 0.34 | 6.4x | 0.95 | 0.09 | 11.1x |
| counters | 823543 | 3.48 | 0.67 | 5.2x | 2.77 | 0.22 | 12.7x |
| liveness | 38880 | 4.23 | 0.16 | 25.8x | 2.92 | 0.10 | 29.2x |
| log | 31501 | 0.66 | 0.05 | 14.4x | 0.57 | 0.03 | 21.6x |
| mutex | 11365 | 0.45 | 0.02 | 20.7x | 0.42 | 0.02 | 23.2x |
| partition | 21147 | 0.91 | 0.16 | 5.7x | 0.68 | 0.06 | 11.7x |
| queue | 183680 | 0.94 | 0.12 | 7.9x | 0.83 | 0.05 | 15.2x |
| recursion | 78125 | 1.21 | 0.22 | 5.5x | 0.83 | 0.07 | 11.7x |
| refinement | 30618 | 0.65 | 0.04 | 15.2x | 0.57 | 0.02 | 25.3x |
| symmetry | 21123 | 1.23 | 0.18 | 6.8x | 0.70 | 0.06 | 12.5x |
