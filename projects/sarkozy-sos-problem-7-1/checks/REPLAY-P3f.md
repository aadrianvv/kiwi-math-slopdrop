# Replay: composite graded fillers and prime carries (P3f)

Files: [`mixed-sign-composite-graded-fillers.md`](../mixed-sign-composite-graded-fillers.md),
[`universal-carry-certificate.md`](../universal-carry-certificate.md),
[`composite-scheduling.md`](../composite-scheduling.md),
[`mixed-sign-prime-carries.md`](../mixed-sign-prime-carries.md).
Environment used in the verification campaign: Linux x86-64, Python 3.13, standard library only.

The proofs are purely mathematical (computation role: SANITY-ONLY). The grouped-count checks
mentioned in the composite note (116, 46 and 790 parameter choices) were not bundled; this
script is an independent, smaller replacement. The root scripts `verify_125.py`,
`verify_fillers.py`, `verify_finite_quartics.py` do not concern these files.

| Command (from `projects/sarkozy-sos-problem-7-1/`) | Role | Runtime |
|---|---|---|
| `python3 checks/p3f_composite_check.py` | SANITY-ONLY | about 7 s |

Expected stdout (exit status 0, deterministic, seeded); sha256 of stdout
`c3ac5930b3b63ee3f9039b536324a71b5041767c0484a1f0212184f64f7488cf`:

```
family 1: 10 parameter choices
example parts [778, 779, 780, 782] C0 9375
CRT family: 94 parameter choices
universal congruence checks: 7051
(-1,-1,-2,2): terminal [-4, 2] g 2 B 1 K [2] (g-1)(S-B)= 1 < min K = 2
ALL PASS
```

What is checked:

1. First family ($`P=p^e`$, $`a=P-1`$, $`B=P-p-1`$, $`1<t<p`$, $`\gcd(t,a)=1`$, $`p\le11`$, parts
   $`B_i`$ = $`t+1`$ near-equal distinct integers with $`tB_i<P`$): primitivity; no positive
   subset sum is a multiple of $`a`$; $`C_0=Pt`$; carry gcds $`d_{p,1}=P`$ and
   $`d_{p,h}=p^{e-h+1}<a`$ for $`2\le h\le e`$; the $`q`hmBccertificate gcds for $`q\mid t`$; the low
   source $`(PtB_i,(-aPp)^{[t]})`$; spare raw stock $`t`$; multipliers $`\equiv P\pmod a`$ in
   $`[1,P]`$ are $`\{1,P\}`$; the cycle profile increment has $`p`hmBcvaluation $`t`$. The example
   $`p=5,t=3,e=5`$ gives parts $`(778,779,780,782)`$ and $`C_0=9375`$.
2. No-progression family ($`p\in\{2,3,5\}`$, $`t\le9`$, six exponents above the threshold each):
   the CRT choice of $`j`$, $`\gcd(a,Pt)=\gcd(a,B)=1`$, primitivity, $`C_0=Pt`$, $`d_{p,1}=P`$,
   $`d_{p,h}=p^{e-h+1}<a`$, spare stock $`jt<jL`$, multipliers $`\{j,P\}`$.
3. Forward direction of the universal congruence ($`p^h\mid r_A(n)`$ whenever $`d_{p,h}\nmid n`$)
   and the reduction $`r_A(gd)\equiv H_A(d)\pmod p`$ on random six-element sets for
   $`(6,-1,-1,-1,-3,-3)`$, $`(8,-1,-1,-2,-3,-3)`$, $`(2,-1,-1,-2)`$, $`(4,-1,-1,-1,-1,-2)`$.
4. The hypothesis of the one-positive theorem for $`(-1,-1,-2,2)`$ (used by entry P3c).

Not checked: the progression family of the middle section of the composite note, the converse
of the universal congruence, and the scheduling arguments (which are not computational).
