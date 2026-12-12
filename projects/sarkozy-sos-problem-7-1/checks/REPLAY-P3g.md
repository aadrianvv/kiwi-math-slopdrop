# Replay: quartic finite lifts, fillers and repair obstructions (P3g)

Files: [`mixed-sign-quartic-universal-clean-lift.md`](../mixed-sign-quartic-universal-clean-lift.md) and the seven
notes it lists (dyadic reservoir, 8/12 fillers, three protected targets, 58/64, first shadow,
protected site, monotone shadow). Environment: Linux x86-64, Python 3.13, standard library only.

| Command (from `projects/sarkozy-sos-problem-7-1/`) | Role | Runtime | stdout sha256 |
|---|---|---|---|
| `python3 verify_finite_quartics.py` | THEOREM-CRITICAL for the exact certificates (58/64, three-protected, 32/36); sanity for the dyadic bound (m ≤ 10) | < 0.1 s | `0a166c0b…f1ef` |
| `python3 verify_fillers.py` | SANITY-ONLY (384 instances of the 8/12 lemma) | 0.3 s | `029915b4…002b` |
| `python3 checks/p3g_finite_quartics_check.py` | SANITY-ONLY (added in the campaign) | < 0.1 s | `9bd0132c…63f2` |

Expected outputs (exit status 0, deterministic):

```
$ python3 verify_finite_quartics.py
Shared fixture and ten dyadic truncations passed.
Three-target protection and both superseded 32/36 fillers passed.
$ python3 verify_fillers.py
384 exact filler placements passed
$ python3 checks/p3g_finite_quartics_check.py
06 protected site, 58/64 at U in {211,...,5000}, dyadic m<=16, first-shadow block, universal lift: checked
ALL PASS
```

The root scripts behave as in `review/replay-baseline.tsv`. `verify_finite_quartics.py` checks the
58/64 certificate at $`U=1000`$ only; the campaign script adds the boundary value $`U=211`$ and others.
`verify_fillers.py` tests the 8/12 lemma for $`a,b\le7`$, a fixed $`E=\{1,3,7,10\}`$, targets below
55 and one choice of $`T,U`$; the lemma itself is proved in general in its note. The monotone-shadow
and protected-site obstructions, and the bound 48 for all $`m`$, are proved by hand.
