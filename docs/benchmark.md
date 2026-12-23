# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.24 | 0.37 | 6.0x | 1.44 | 0.18 | 8.1x |
| counters | 823543 | 3.84 | 0.72 | 5.3x | 4.07 | 0.44 | 9.2x |
| liveness | 38880 | 4.68 | 0.21 | 22.5x | 2.83 | 0.14 | 20.1x |
| log | 31501 | 0.81 | 0.05 | 16.5x | 0.79 | 0.04 | 21.6x |
| mutex | 11365 | 0.65 | 0.02 | 30.0x | 0.67 | 0.02 | 41.5x |
| partition | 21147 | 1.14 | 0.16 | 6.9x | 1.08 | 0.09 | 12.3x |
| queue | 183680 | 1.17 | 0.14 | 8.7x | 1.21 | 0.11 | 11.2x |
| recursion | 78125 | 1.48 | 0.29 | 5.1x | 1.21 | 0.15 | 8.3x |
| refinement | 30618 | 0.94 | 0.06 | 16.1x | 0.87 | 0.03 | 29.4x |
| symmetry | 21123 | 1.50 | 0.15 | 10.0x | 1.18 | 0.08 | 15.0x |
| walk | 768 | 1.31 | 0.22 | 6.0x | 1.28 | 0.11 | 12.2x |
