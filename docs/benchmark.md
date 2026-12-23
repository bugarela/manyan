# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1018-aws, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.38 | 0.47 | 5.1x | 1.62 | 0.21 | 7.7x |
| counters | 823543 | 4.01 | 0.92 | 4.3x | 3.64 | 0.53 | 6.9x |
| liveness | 38880 | 4.34 | 0.27 | 16.3x | 2.95 | 0.15 | 19.1x |
| log | 31501 | 0.88 | 0.06 | 14.2x | 0.89 | 0.04 | 23.2x |
| mutex | 11365 | 0.72 | 0.03 | 26.3x | 0.70 | 0.02 | 40.7x |
| partition | 21147 | 1.24 | 0.22 | 5.7x | 1.11 | 0.10 | 11.0x |
| queue | 183680 | 1.26 | 0.18 | 7.1x | 1.19 | 0.12 | 10.1x |
| recursion | 78125 | 1.50 | 0.33 | 4.5x | 1.29 | 0.16 | 8.2x |
| refinement | 30618 | 0.93 | 0.06 | 14.9x | 0.92 | 0.03 | 28.5x |
| symmetry | 21123 | 1.62 | 0.18 | 8.9x | 1.24 | 0.09 | 14.2x |
| walk | 768 | 1.27 | 0.24 | 5.4x | 1.30 | 0.11 | 12.0x |
