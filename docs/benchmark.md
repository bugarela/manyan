# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1018-aws, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.35 | 0.44 | 5.3x | 1.61 | 0.20 | 8.0x |
| counters | 823543 | 4.06 | 0.92 | 4.4x | 3.77 | 0.57 | 6.6x |
| liveness | 38880 | 4.32 | 0.27 | 16.3x | 2.93 | 0.16 | 17.9x |
| log | 31501 | 0.93 | 0.06 | 15.2x | 0.91 | 0.04 | 20.8x |
| mutex | 11365 | 0.72 | 0.03 | 26.1x | 0.73 | 0.02 | 42.4x |
| partition | 21147 | 1.24 | 0.22 | 5.7x | 1.11 | 0.11 | 10.3x |
| queue | 183680 | 1.25 | 0.17 | 7.4x | 1.19 | 0.12 | 10.3x |
| recursion | 78125 | 1.45 | 0.32 | 4.6x | 1.27 | 0.17 | 7.4x |
| refinement | 30618 | 0.92 | 0.06 | 15.6x | 0.90 | 0.03 | 28.6x |
| symmetry | 21123 | 1.61 | 0.18 | 8.8x | 1.18 | 0.09 | 13.0x |
