# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.64 | 0.48 | 5.5x | 1.77 | 0.23 | 7.8x |
| counters | 823543 | 4.59 | 0.98 | 4.7x | 5.44 | 0.67 | 8.1x |
| liveness | 38880 | 4.84 | 0.29 | 16.8x | 3.29 | 0.16 | 19.9x |
| log | 31501 | 1.02 | 0.07 | 15.2x | 1.02 | 0.05 | 21.5x |
| mutex | 11365 | 0.82 | 0.03 | 27.3x | 0.77 | 0.02 | 41.1x |
| partition | 21147 | 1.40 | 0.23 | 6.0x | 1.24 | 0.12 | 10.4x |
| queue | 183680 | 1.38 | 0.18 | 7.5x | 1.39 | 0.13 | 11.0x |
| recursion | 78125 | 1.64 | 0.35 | 4.7x | 1.43 | 0.19 | 7.5x |
| refinement | 30618 | 1.03 | 0.07 | 15.1x | 1.02 | 0.04 | 29.1x |
| symmetry | 21123 | 1.75 | 0.19 | 9.0x | 1.34 | 0.10 | 13.7x |
| walk | 768 | 1.45 | 0.25 | 5.7x | 1.45 | 0.12 | 12.2x |
