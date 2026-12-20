# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1018-aws, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.38 | 0.46 | 5.2x | 1.61 | 0.21 | 7.7x |
| counters | 823543 | 4.13 | 0.91 | 4.6x | 3.56 | 0.59 | 6.0x |
| liveness | 38880 | 4.41 | 0.27 | 16.6x | 3.00 | 0.17 | 17.6x |
| log | 31501 | 0.93 | 0.06 | 15.0x | 0.90 | 0.04 | 21.1x |
| mutex | 11365 | 0.71 | 0.03 | 25.5x | 0.69 | 0.02 | 39.7x |
| partition | 21147 | 1.26 | 0.22 | 5.8x | 1.12 | 0.11 | 10.3x |
| queue | 183680 | 1.24 | 0.17 | 7.2x | 1.20 | 0.12 | 10.4x |
| recursion | 78125 | 1.46 | 0.33 | 4.4x | 1.27 | 0.17 | 7.3x |
| refinement | 30618 | 0.92 | 0.06 | 15.2x | 0.90 | 0.03 | 28.5x |
| symmetry | 21123 | 1.60 | 0.18 | 8.9x | 1.23 | 0.09 | 14.1x |
| walk | 768 | 1.30 | 0.23 | 5.6x | 1.29 | 0.11 | 11.9x |
