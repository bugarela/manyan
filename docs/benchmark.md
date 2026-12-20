# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1018-aws, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.44 | 0.46 | 5.4x | 1.63 | 0.21 | 7.7x |
| counters | 823543 | 4.16 | 0.92 | 4.5x | 3.83 | 0.60 | 6.3x |
| liveness | 38880 | 4.37 | 0.26 | 16.7x | 2.95 | 0.16 | 18.6x |
| log | 31501 | 0.94 | 0.06 | 15.2x | 0.92 | 0.04 | 20.9x |
| mutex | 11365 | 0.75 | 0.03 | 27.1x | 0.72 | 0.02 | 42.2x |
| partition | 21147 | 1.25 | 0.21 | 5.9x | 1.11 | 0.11 | 10.5x |
| queue | 183680 | 1.27 | 0.17 | 7.3x | 1.21 | 0.12 | 10.2x |
| recursion | 78125 | 1.51 | 0.33 | 4.6x | 1.30 | 0.18 | 7.3x |
| refinement | 30618 | 0.92 | 0.06 | 15.6x | 0.90 | 0.03 | 28.4x |
| symmetry | 21123 | 1.61 | 0.18 | 9.1x | 1.22 | 0.09 | 13.7x |
| walk | 768 | 1.31 | 0.23 | 5.6x | 1.30 | 0.11 | 12.2x |
