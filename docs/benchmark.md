# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1018-aws, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.37 | 0.46 | 5.2x | 1.60 | 0.20 | 7.9x |
| counters | 823543 | 3.97 | 0.89 | 4.4x | 3.52 | 0.50 | 7.1x |
| liveness | 38880 | 4.26 | 0.26 | 16.2x | 2.82 | 0.17 | 16.7x |
| log | 31501 | 0.88 | 0.06 | 14.5x | 0.88 | 0.04 | 23.1x |
| mutex | 11365 | 0.70 | 0.03 | 26.0x | 0.68 | 0.02 | 40.3x |
| partition | 21147 | 1.22 | 0.22 | 5.6x | 1.10 | 0.10 | 11.1x |
| queue | 183680 | 1.25 | 0.17 | 7.4x | 1.16 | 0.11 | 10.2x |
| recursion | 78125 | 1.42 | 0.33 | 4.3x | 1.21 | 0.15 | 7.9x |
| refinement | 30618 | 0.89 | 0.06 | 15.2x | 0.90 | 0.03 | 28.3x |
| symmetry | 21123 | 1.57 | 0.18 | 8.8x | 1.18 | 0.08 | 14.0x |
| walk | 768 | 1.25 | 0.24 | 5.2x | 1.27 | 0.11 | 11.4x |
