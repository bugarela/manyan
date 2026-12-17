# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.86 | 0.48 | 5.9x | 1.84 | 0.23 | 7.8x |
| counters | 823543 | 4.69 | 1.13 | 4.1x | 4.42 | 0.66 | 6.7x |
| liveness | 38880 | 5.81 | 0.27 | 21.5x | 3.63 | 0.17 | 21.6x |
| log | 31501 | 1.03 | 0.07 | 14.9x | 1.01 | 0.07 | 15.1x |
| mutex | 11365 | 0.83 | 0.03 | 25.3x | 0.80 | 0.02 | 36.8x |
| partition | 21147 | 1.39 | 0.23 | 6.1x | 1.25 | 0.16 | 7.6x |
| queue | 183680 | 1.38 | 0.19 | 7.1x | 1.37 | 0.14 | 9.9x |
| recursion | 78125 | 1.77 | 0.41 | 4.3x | 1.40 | 0.22 | 6.4x |
| refinement | 30618 | 1.07 | 0.08 | 13.5x | 1.02 | 0.04 | 25.3x |
| symmetry | 21123 | 1.84 | 0.22 | 8.4x | 1.38 | 0.11 | 12.8x |
