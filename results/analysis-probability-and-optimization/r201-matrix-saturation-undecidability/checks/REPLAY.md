# R201: finite checks for saturated linear dynamics

**Role: SANITY-ONLY.** The [main proof](../PROOF.md) and its two
companions are mathematical reductions. This script does not test
undecidability or quantify over arbitrary trajectories.

From the directory containing `PROOF.md`, run:

```sh
python3 -I -B checks/verify.py
```

Use Python 3.12 with assertions enabled (no `-O`). The [script](verify.py)
uses only the Python standard library. The replay used Python 3.12.16
on Linux x86-64 and took about 3 seconds. Expected exit code: 0.

```text
21 layer inputs: [18, 19, 10587, 10587, 5915, 5915, 3579, 3579, 2411, 2411, 1827, 1827, 1535, 1535, 1389, 1389, 1316, 2557, 1316, 20, 54] sum: 59786
Signed minimum, clock and output gates checked on /8 grid; Q5 at k=1..29
Scans checked against a literal tape: 867 including exhausted scans
```

* The widths are counted before the final return to the input block.
  The script checks the 41-step matrix exponent, tripled dimension
  and auxiliary-block index congruence of the [invertible companion](../INVERTIBLE.md).
* Fractions on the grid of eighths test the signed minimum and clock
  gates, not the continuous identities for all inputs. The script also
  tests the two-dimensional nilpotence-time example for 29 values of
  the requested transient length.
* A tape with a three-symbol alphabet is initialized on four cells
  against a zero background, in each of four states. The script tries
  all such starts, comparing up to eight scans per start against a
  literal tape. It includes moves in both directions, stays, and
  halting scans. This does **not** test the independent
  [ternary-matrix construction](../TERNARY.md).

SHA-256 of `checks/verify.py`:

```text
a82926af838e2472198f15496e0979e7489834ede853222a1136ef48d34154c8
```
