# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.83 | 0.53 | 5.4x | 2.01 | 0.25 | 8.0x |
| counters | 823543 | 4.95 | 1.04 | 4.8x | 5.49 | 0.64 | 8.6x |
| liveness | 38880 | 5.12 | 0.30 | 17.2x | 3.60 | 0.19 | 19.0x |
| log | 31501 | 1.07 | 0.07 | 15.3x | 1.08 | 0.05 | 22.6x |
| mutex | 11365 | 0.88 | 0.03 | 29.2x | 0.84 | 0.02 | 41.2x |
| partition | 21147 | 1.47 | 0.25 | 6.0x | 1.34 | 0.13 | 10.2x |
| queue | 183680 | 1.49 | 0.19 | 8.0x | 1.49 | 0.14 | 10.4x |
| recursion | 78125 | 1.78 | 0.39 | 4.6x | 1.55 | 0.19 | 8.0x |
| refinement | 30618 | 1.13 | 0.07 | 15.9x | 1.11 | 0.04 | 26.2x |
| symmetry | 21123 | 1.92 | 0.21 | 9.4x | 1.48 | 0.10 | 14.4x |
| walk | 768 | 1.59 | 0.27 | 6.0x | 1.57 | 0.14 | 11.0x |
