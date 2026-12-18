# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1018-aws, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.36 | 0.45 | 5.2x | 1.60 | 0.21 | 7.8x |
| counters | 823543 | 4.06 | 0.91 | 4.5x | 3.50 | 0.56 | 6.3x |
| liveness | 38880 | 4.29 | 0.26 | 16.6x | 2.76 | 0.15 | 18.7x |
| log | 31501 | 0.90 | 0.06 | 15.1x | 0.87 | 0.05 | 17.7x |
| mutex | 11365 | 0.70 | 0.03 | 25.5x | 0.67 | 0.02 | 39.9x |
| partition | 21147 | 1.23 | 0.21 | 5.7x | 1.09 | 0.13 | 8.6x |
| queue | 183680 | 1.23 | 0.17 | 7.4x | 1.14 | 0.11 | 10.2x |
| recursion | 78125 | 1.42 | 0.32 | 4.4x | 1.22 | 0.16 | 7.4x |
| refinement | 30618 | 0.88 | 0.06 | 14.4x | 0.90 | 0.03 | 27.8x |
| symmetry | 21123 | 1.58 | 0.18 | 8.7x | 1.21 | 0.09 | 13.4x |
