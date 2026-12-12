# Replay: mixed-sign families in arbitrary arity (P3d)

File: [`05-signed-families.md`](../05-signed-families.md).
Environment used in the verification campaign: Linux x86-64, Python 3.13, standard library only.

The proof is purely mathematical (computation role: SANITY-ONLY). The root scripts
`verify_125.py`, `verify_fillers.py`, `verify_finite_quartics.py` do not concern this file.

| Command (from `projects/sarkozy-sos-problem-7-1/`) | Role | Runtime |
|---|---|---|
| `python3 checks/p3d_signed_families_check.py` | SANITY-ONLY | under 1 s |

Expected stdout (exit status 0, deterministic); sha256 of stdout
`d59f294f8d2b73e266704715fa91c3865fb16430de691d837cd05d928066dbbb`:

```
lists checked: 1010  C0 distribution: {1: 881, 2: 108, 3: 14, 4: 5, 6: 2}
lists with gcd of primitive increments equal to C0: 1010
ALL PASS
```

What is checked, for every admissible mixed-sign list with nonzero total of length 2 to 4 with
coefficients in $`[-6,6]`$ and of length 5 with coefficients in $`[-4,4]`$:

1. All profiles $`s`$ (labelled nonempty same-sign groups) and their increments $`\mu(s)`$ are
   enumerated; no allocation with a mixed-sign group produces a profile vector (the equality
   case of the absolute-weight bound used in the safe-block construction).
2. $`C_0\mid D`$, where $`D`$ is the gcd of $`\mu(s)`$ over primitive profiles (consistent with
   the necessity in `04-ordered-divisibility.md`), and $`D=1`$ whenever $`C_0=1`$ (situation 3).
3. Distinct coefficients, and $`\gcd(P,N)=1`$, each imply $`C_0=1`$ (the nesting remark), and
   under $`\gcd(P,N)=1`$ every profile is primitive (situation 2).

The script would print `FAIL` lines and exit 1 if any check failed.
