# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.61 | 0.63 | 5.8x | 2.37 | 0.30 | 7.9x |
| counters | 823543 | 5.67 | 1.35 | 4.2x | 5.06 | 0.76 | 6.7x |
| liveness | 38880 | 6.94 | 0.35 | 19.8x | 4.33 | 0.22 | 19.9x |
| log | 31501 | 1.32 | 0.09 | 14.6x | 1.29 | 0.06 | 21.3x |
| mutex | 11365 | 1.10 | 0.04 | 28.2x | 1.02 | 0.03 | 39.4x |
| partition | 21147 | 1.80 | 0.31 | 5.7x | 1.58 | 0.15 | 10.3x |
| queue | 183680 | 1.77 | 0.24 | 7.5x | 1.64 | 0.17 | 9.6x |
| recursion | 78125 | 2.13 | 0.51 | 4.2x | 1.73 | 0.25 | 6.8x |
| refinement | 30618 | 1.34 | 0.09 | 14.3x | 1.30 | 0.05 | 25.6x |
| symmetry | 21123 | 2.34 | 0.27 | 8.8x | 1.79 | 0.13 | 14.0x |
| walk | 768 | 1.99 | 0.42 | 4.7x | 1.99 | 0.19 | 10.3x |
