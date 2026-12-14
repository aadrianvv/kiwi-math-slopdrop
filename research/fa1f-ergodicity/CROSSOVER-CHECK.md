# Independent numerical check of the FA-1f density crossover

This is a sanity check of [DENSITY.md](DENSITY.md), **not part of its proof**. The C++ replay uses the continuous-time one-clock model on a cycle of 4096 sites, all initially infected. Each facilitated infected site recovers at rate 1−q; each facilitated healthy site is infected at rate q. A site with two infected neighbors is not given double rate. The event sampler maintains separate birth and death sets and samples the corresponding exponential waiting time. There are 128 runs at each q, with a fixed seed; the three times on a path are not independent. Values are mean infection density divided by q, with one Monte Carlo standard error across runs. Finite-size and finite-q errors are not included.

```sh
g++ -O3 -std=c++17 check_crossover.cpp -o check_crossover
./check_crossover
```

| q | at scaled t = 0.1 | at scaled t = 0.5 | at scaled t = 1 |
|---:|---:|---:|---:|
| 0.100 | 1.89962 ± 0.00345 | 1.29194 ± 0.00372 | 1.14151 ± 0.00385 |
| 0.050 | 2.10880 ± 0.00516 | 1.34438 ± 0.00508 | 1.16982 ± 0.00551 |
| 0.025 | 2.21489 ± 0.00758 | 1.37306 ± 0.00786 | 1.18935 ± 0.00805 |
| Predicted limit | 2.32854 | 1.39559 | 1.19964 |

The numbers approach the prediction as q decreases, with substantial finite-q bias still visible at the earliest time. Random draws and the output need not be bit-identical across implementations of the C++ standard library.
