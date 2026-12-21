# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.54 | 0.63 | 5.6x | 2.35 | 0.31 | 7.7x |
| counters | 823543 | 5.62 | 1.34 | 4.2x | 4.90 | 0.76 | 6.5x |
| liveness | 38880 | 6.87 | 0.35 | 19.6x | 4.47 | 0.23 | 19.4x |
| log | 31501 | 1.34 | 0.09 | 15.0x | 1.33 | 0.06 | 22.0x |
| mutex | 11365 | 1.09 | 0.04 | 27.9x | 1.02 | 0.03 | 40.2x |
| partition | 21147 | 1.80 | 0.31 | 5.8x | 1.57 | 0.15 | 10.3x |
| queue | 183680 | 1.75 | 0.24 | 7.4x | 1.68 | 0.18 | 9.5x |
| recursion | 78125 | 2.15 | 0.50 | 4.3x | 1.71 | 0.26 | 6.7x |
| refinement | 30618 | 1.35 | 0.09 | 14.7x | 1.30 | 0.05 | 25.8x |
| symmetry | 21123 | 2.31 | 0.27 | 8.5x | 1.79 | 0.13 | 14.1x |
| walk | 768 | 1.93 | 0.43 | 4.5x | 2.01 | 0.20 | 10.1x |
