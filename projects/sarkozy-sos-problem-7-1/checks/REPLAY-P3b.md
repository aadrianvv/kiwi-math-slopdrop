# Replay: zero-total forms and the ordered divisor (P3b)

Files: [`01-ordered-total-zero.md`](../01-ordered-total-zero.md),
[`04-ordered-divisibility.md`](../04-ordered-divisibility.md).
Environment used in the verification campaign: Linux x86-64, Python 3.13, standard library only.

Both proofs are purely mathematical (computation role: SANITY-ONLY). The bundled root scripts
`verify_125.py`, `verify_fillers.py`, `verify_finite_quartics.py` do not concern these files.

| Command (from `projects/sarkozy-sos-problem-7-1/`) | Role | Runtime |
|---|---|---|
| `python3 checks/p3b_zero_total_check.py` | SANITY-ONLY | about 1.5 CPU-minutes (2–5 min wall on a shared machine) |

Expected stdout ends with `ALL PASS`; exit status 0. The run is deterministic (seeded); sha256 of
stdout: `306747c18b7166bad82ec542a688ae9bc39844912690602a2e17a8f89b32f051`. Key lines:

```
Part 1: 105 admissible zero-total lists (length 2..5, |k| <= 6) checked
Part 2: orbit divisibility p^E_p | R_A(n) (p not dividing n) checked at 99468 (set, n, p) cases
Part 3: (1, 1, -2), M schedule, c=8: R_A(n) = 8 for all 1 <= n <= 12  (|A|=102, max A has 289 bits)
Part 3: (1, 1, -2), C_0 schedule, c=10: R_A(n) = 10 for all 1 <= n <= 12  (|A|=180, max A has 513 bits)
Part 3: (-3, 1, 2), M schedule, c=6: R_A(n) = 6 for all 1 <= n <= 12  (|A|=174, max A has 609 bits)
Part 3: (1, 1, 1, -3), C_0 schedule, c=33: R_A(n) = 33 for all 1 <= n <= 6  (|A|=138, max A has 396 bits)
Part 3: (1, 1, 1, -3), M schedule, c=108: R_A(n) = 108 for all 1 <= n <= 4  (|A|=260, max A has 806 bits)
Part 3: (-3, -1, 2, 2), C_0 schedule, c=7: R_A(n) = 7 for all 1 <= n <= 6  (|A|=126, max A has 517 bits)
ALL PASS
```

What is checked:

1. For all 105 zero-total lists of length 2–5 with entries in $`[-6,6]\setminus\{0\}`$ that are primitive and have no proper zero-sum sublist, the script enumerates the grouping types $`q`$ and allocation numbers $`\mu(q,h)`$. It checks that $`\mu(q_*,1)=M`$, that types of full absolute weight (the primitive pure profiles) never occur with $`h>1`$, and that the gcd of their increments $`\mu(q,1)`$ equals $`C_0`$. This last identity is the key step of the sharp-divisor proof.
2. Orbit divisibility (04, item 3) for random finite sets: $`p^{E_p}\mid R_A(n)`$ whenever $`p\nmid n`$.
3. The controlled-extension schedules of 01, both the $`M`$-version and the $`C_0`$-version, are run with genericity of the kernel vector checked exactly. The final finite set is then counted by brute force and gives $`R_A(n)=c`$ for every $`1\le n\le n_{\max}`$. The script uses small constants instead of the proof's (much larger) constants and would abort if an old count exceeded its target. For $`(1,1,1,-3)`$, $`c=33`$ is an odd multiple of $`C_0=3`$, so it is not a multiple of $`M=6`$; this illustrates the sharp divisor.
