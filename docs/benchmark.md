# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.29 | 0.60 | 5.5x | 2.33 | 0.29 | 8.1x |
| counters | 823543 | 5.55 | 1.22 | 4.5x | 5.62 | 0.89 | 6.3x |
| liveness | 38880 | 6.10 | 0.35 | 17.7x | 4.20 | 0.23 | 18.5x |
| log | 31501 | 1.29 | 0.08 | 15.6x | 1.21 | 0.06 | 18.6x |
| mutex | 11365 | 1.01 | 0.04 | 27.6x | 1.00 | 0.02 | 40.3x |
| partition | 21147 | 1.73 | 0.30 | 5.8x | 1.53 | 0.16 | 9.6x |
| queue | 183680 | 1.68 | 0.22 | 7.5x | 1.67 | 0.18 | 9.4x |
| recursion | 78125 | 2.03 | 0.46 | 4.4x | 1.76 | 0.27 | 6.6x |
| refinement | 30618 | 1.29 | 0.09 | 14.9x | 1.28 | 0.05 | 25.6x |
| symmetry | 21123 | 2.20 | 0.24 | 9.3x | 1.67 | 0.12 | 13.5x |
