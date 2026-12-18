# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.55 | 0.63 | 5.6x | 2.40 | 0.31 | 7.8x |
| counters | 823543 | 5.53 | 1.34 | 4.1x | 5.21 | 0.80 | 6.5x |
| liveness | 38880 | 6.69 | 0.34 | 19.9x | 4.30 | 0.22 | 19.5x |
| log | 31501 | 1.36 | 0.09 | 16.0x | 1.26 | 0.08 | 15.3x |
| mutex | 11365 | 1.09 | 0.04 | 28.1x | 1.01 | 0.03 | 39.6x |
| partition | 21147 | 1.80 | 0.31 | 5.8x | 1.57 | 0.22 | 7.3x |
| queue | 183680 | 1.70 | 0.23 | 7.2x | 1.67 | 0.17 | 9.7x |
| recursion | 78125 | 2.09 | 0.49 | 4.3x | 1.71 | 0.28 | 6.1x |
| refinement | 30618 | 1.35 | 0.09 | 14.7x | 1.30 | 0.05 | 26.2x |
| symmetry | 21123 | 2.34 | 0.27 | 8.8x | 1.76 | 0.13 | 13.1x |
