# Benchmark

<!-- results -->

Measured on arm64 Darwin 25.5.0, best of 10 runs, wall-clock seconds, with 1 worker and with 8.

| spec | distinct states | TLC | Manyan | speedup | TLC (8) | Manyan (8) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.20 | 0.34 | 6.4x | 0.93 | 0.09 | 10.8x |
| counters | 823543 | 3.55 | 0.66 | 5.4x | 2.79 | 0.22 | 12.9x |
| liveness | 38880 | 4.29 | 0.16 | 26.5x | 2.84 | 0.10 | 28.0x |
| log | 31501 | 0.65 | 0.05 | 14.4x | 0.57 | 0.03 | 21.3x |
| mutex | 11365 | 0.45 | 0.02 | 21.0x | 0.42 | 0.02 | 23.6x |
| partition | 21147 | 0.91 | 0.16 | 5.7x | 0.67 | 0.06 | 11.4x |
| queue | 183680 | 0.95 | 0.12 | 8.2x | 0.83 | 0.05 | 15.2x |
| recursion | 78125 | 1.21 | 0.22 | 5.5x | 0.82 | 0.07 | 11.7x |
| refinement | 30618 | 0.65 | 0.04 | 15.8x | 0.54 | 0.02 | 24.3x |
| symmetry | 21123 | 1.23 | 0.19 | 6.4x | 0.68 | 0.06 | 12.0x |
