# Replay — Audit 2.3

## Lean replay

From the repository root, run `bash formalization/replays/check-audit2-3.sh` with the pinned Lean toolchain and mathlib dependencies. The script builds the all-order degree-six theorem, checks each contributing module with warnings as errors, and validates its printed axioms. The Python computations below provide independent sanity checks.

## Python sanity checks

Role: **SANITY-ONLY**. The theorem is proved analytically in `../PROOF.md`; no step uses
either script.

Environment: Python 3.13; `sextic_charge_identities.py` needs the standard library only;
`covers-sextic-screen.py` needs `numpy`, `scipy` (HiGHS MILP). Run from this entry's
directory.

```
python3 checks/sextic_charge_identities.py                       # ~4 s
for n in 4 5 6 7; do python3 checks/covers-sextic-screen.py $n 90; done   # ~2-8 s each
```

Expected output of the first command (verbatim):

```
(a) slack table OK: {'6': 53, '42': 27, '33': 16, '222': 18}
(b),(c) L(n), T(n)=L2(6,n), 144(T-L) and slack-type counts OK for n=1..40
(d) identity (1) and inequalities (2)-(5) hold on random covers, n=1..8
(e) n=1: exact minimum cover = 1 = T(n)
(e) n=2: exact minimum cover = 3 = T(n)
(e) n=3: exact minimum cover = 9 = T(n)
ALL SANITY CHECKS PASSED
```

For the MILP screen, the first printed line is `n (quintics, sextics) T(n)`, e.g.
`4 (56, 84) 20`, `5 (126, 210) 42`, `6 (252, 462) 75`, `7 (462, 924) 132`, and the result
message is `The problem is infeasible.` (no cover of size `T(n)-1`). This is a
floating-point MILP solve, so it is evidence only.
