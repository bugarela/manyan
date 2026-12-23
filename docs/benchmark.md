# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1018-aws, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.36 | 0.46 | 5.2x | 1.56 | 0.20 | 7.6x |
| counters | 823543 | 4.06 | 0.91 | 4.4x | 3.61 | 0.51 | 7.1x |
| liveness | 38880 | 4.29 | 0.26 | 16.3x | 2.93 | 0.16 | 18.5x |
| log | 31501 | 0.89 | 0.06 | 14.6x | 0.87 | 0.04 | 23.1x |
| mutex | 11365 | 0.70 | 0.03 | 25.2x | 0.71 | 0.02 | 41.5x |
| partition | 21147 | 1.23 | 0.22 | 5.7x | 1.09 | 0.10 | 10.9x |
| queue | 183680 | 1.24 | 0.17 | 7.3x | 1.22 | 0.11 | 10.6x |
| recursion | 78125 | 1.45 | 0.33 | 4.4x | 1.26 | 0.16 | 8.1x |
| refinement | 30618 | 0.91 | 0.06 | 15.4x | 0.91 | 0.03 | 28.6x |
| symmetry | 21123 | 1.60 | 0.18 | 8.7x | 1.20 | 0.09 | 13.8x |
| walk | 768 | 1.32 | 0.23 | 5.6x | 1.27 | 0.11 | 11.7x |
