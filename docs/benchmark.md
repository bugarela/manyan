# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1018-aws, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.36 | 0.45 | 5.3x | 1.62 | 0.21 | 7.9x |
| counters | 823543 | 3.96 | 0.90 | 4.4x | 3.46 | 0.54 | 6.4x |
| liveness | 38880 | 4.28 | 0.26 | 16.3x | 2.95 | 0.15 | 20.3x |
| log | 31501 | 0.90 | 0.06 | 14.9x | 0.87 | 0.04 | 21.5x |
| mutex | 11365 | 0.71 | 0.03 | 26.0x | 0.69 | 0.02 | 41.1x |
| partition | 21147 | 1.21 | 0.21 | 5.6x | 1.10 | 0.10 | 10.6x |
| queue | 183680 | 1.21 | 0.17 | 7.2x | 1.18 | 0.11 | 10.5x |
| recursion | 78125 | 1.46 | 0.32 | 4.5x | 1.27 | 0.18 | 7.2x |
| refinement | 30618 | 0.92 | 0.06 | 15.6x | 0.91 | 0.03 | 29.1x |
| symmetry | 21123 | 1.61 | 0.18 | 9.0x | 1.18 | 0.09 | 13.3x |
