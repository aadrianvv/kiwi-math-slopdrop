# Replay — Wave 13.4 (all checks SANITY-ONLY)

The proof is computer-free. Environment used in the verification campaign: Linux x86-64,
Python 3.13, standard library only.

```
cd partials/wave-13-4-all-finite-depth-pop-stack-gf/checks
python3 replay_all_depth_pop_stack.py     # about 5 s
python3 brute_force_machine.py            # about 20 s; imports the first script
```

`replay_all_depth_pop_stack.py` expands `E = I + xUEDE`, `P = E + xEUP` to order 30 for
depths 1–10 and compares `e_I^T P 1_acc` with a coefficient recursion over the same
blocks (so it checks the automaton against the block decomposition), and depth 1 with
the Catalan numbers. Expected tail:

```
depth 1: n<= 30 agrees; first terms [1, 1, 2, 5, 14, 42, 132, 429, 1430, 4862]
depth 2: n<= 30 agrees; first terms [1, 1, 2, 6, 23, 100, 471, 2349, 12204, 65344]
depth 3: n<= 30 agrees; first terms [1, 1, 2, 6, 23, 101, 485, 2487, 13393, 74838]
depth 4: n<= 30 agrees; first terms [1, 1, 2, 6, 23, 101, 485, 2488, 13414, 75125]
depth 5: n<= 30 agrees; first terms [1, 1, 2, 6, 23, 101, 485, 2488, 13414, 75126]
...
depth 10: n<= 30 agrees; first terms [1, 1, 2, 6, 23, 101, 485, 2488, 13414, 75126]
310 exact GF coefficients agree with independent block DP.
```

`brute_force_machine.py` decides sortability directly from the machine (MSS
Definition 3.9: at most k distinct values in the pop stack; any push / pop-all
sequence; weakly increasing output) for every inversion sequence of length ≤ 8 and
depths 1–6, and compares the counts with the matrix GF. Expected tail:

```
n=7: brute-force counts for depths 1..6 = [429, 2349, 2487, 2488, 2488, 2488] (match GF)
n=8: brute-force counts for depths 1..6 = [1430, 12204, 13393, 13414, 13414, 13414] (match GF)
brute force agrees with the matrix GF for n<=8, depths 1..6
```

The depth-2 terms 1, 1, 2, 6, 23, 100, 471, 2349 agree with the values printed in MSS §3.1.
During the campaign review an equivalent C++ brute force (not bundled) extended the
comparison to n = 9, 10 for depths 1–6: n = 10 gives
[16796, 358096, 430325, 433515, 433546, 433546], equal to the GF coefficients.
