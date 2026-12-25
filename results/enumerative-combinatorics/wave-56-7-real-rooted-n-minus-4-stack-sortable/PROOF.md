> **ID:** `Wave 56.7` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2025
> **Target / Source:** [arXiv:2503.22067](https://arxiv.org/abs/2503.22067)
> **Verification Status:** ✅ Ranked claim checked in Lean 4 · [exact scope and replay](../../../formalization/SCOPES.md)
> **Scope & Prior-Work Credit:** Real-rootedness at n−4, relative to Zhang–Kitaev's Theorem 2 formula (their v3 §6 leaves real-rootedness open); the n−2 (Brändén; Zhang) and n−3 (Ma, arXiv:2611.37621) diagonals are prior and distinct.
> **Epistemic Status:** AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened and kernel-checked in Lean 4. Peer review remains open.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-56-7.md)
>
> **Lean ranked closure (2026-12-25):** `KiwiLean.Wave56_7.west_diagonal_verified` proves the base value and full `n−4` diagonal for the actual West descent polynomials. The [strict 177-module cold replay](../../../formalization/WAVE56-7-SCOPE.md) passed with 175 reports using only `propext`, `Classical.choice`, and `Quot.sound`; `zhangKitaevFormula_verified` also discharges the formerly external formula hypothesis.

---

# The descent polynomial for (n−4)-stack-sortable permutations is real-rooted

**Target.** Bóna's real-rootedness conjecture for the descent polynomials $`W_{n,t}`$, on the full $`t=n-4`$ diagonal singled out by [Zhang–Kitaev, Theorem 2 and §6](https://arxiv.org/html/2503.22067v3). We prove that $`W_{4,0}=1`$ and for every $`n\ge5`$, $`W_{n,n-4}`$ has $`n-1`$ distinct negative zeros. The full two-parameter problem remains separate. The $`n-3`$ diagonal is already proved by [arXiv:2611.37621v1](https://arxiv.org/html/2611.37621v1#S4); we do not claim it.

**Definitions.** West's stack-sorting map $`s`$ acts by $`s(LnR)=s(L)\,s(R)\,n`$ on a permutation with maximum $`n`$; $`\pi\in S_n`$ is $`t`$-stack-sortable if $`s^t(\pi)`$ is the identity, and $`W_{n,t}(x)=\sum x^{\mathrm{des}\,\pi}`$ over those $`\pi`$. Bóna conjectured that every $`W_{n,t}`$ is real-rooted (quoted in Zhang–Kitaev, arXiv:2503.22067v3, §6 "Concluding remarks", p. 23, which states that log-concavity and real-rootedness of $`W_{n,t}`$ remain unproved). The theorem below uses Zhang–Kitaev's Theorem 2 (p. 4) as an input for $`n\ge6`$:

```math
6W_{n,n-4}=6A_n-26xA_{n-2}-(15n-30)x(x+1)A_{n-3}-\bigl((3n^2-12n+10)(x^3+x)+(12n^2-48n+28)x^2\bigr)A_{n-4}.
```

In Lean, `zhangKitaevFormula_verified` now proves this identity for the actual recursively defined West sorting map and descent polynomials. The final `west_diagonal_verified` therefore has no external formula or enumeration premise; the older `ZhangKitaevFormula` interface remains only as a general conditional lemma.

## Cayley transform and interlacing facts

Write $`A_j(x)`$ for Eulerian descent polynomials, $`D=z^2-1`$, and $`C_j(z)=(1+z)^{j-1}A_j((z-1)/(z+1))`$. We use the Eulerian recurrence

```math
C_{j+1}=D C_j'+2z C_j.
```

The polynomials $`C_j`$ have leading coefficient $`j!`$, parity $`j-1`$, all zeros simple in $`(-1,1)`$, and strict consecutive interlacing. Also the positive zeros of $`C_{j-2}`$ strictly separate those of $`C_j`$, after removing the shared zero at zero where present. These are the standard Eulerian facts and the two-step alternation of [arXiv:2611.37621v1, Corollary 3.4](https://arxiv.org/html/2611.37621v1#S3.SS2). For example, consecutive interlacing follows directly from $`(D C_j)'=C_{j+1}`$ and Rolle's theorem.

Set $`m=n-2`$, $`P=C_m`$, $`Q=C_{m-1}`$, $`R=C_{m-2}`$, and

```math
F=(1+z)^{n-1}W_{n,n-4}((z-1)/(z+1)).
```

For $`n\ge6`$, Zhang–Kitaev's formula gives

```math
F=C_{m+2}-D\bigl(aP+5mzQ+c(z)R\bigr),\quad
a=13/3,\quad c(z)=(3m^2-4)z^2-m^2+8/3.
```

For the last coefficient, use $`(1+z)^4(x+x^3)=2D(z^2+1)`$ and $`(1+z)^4x^2=D^2`$. The parity of $`F`$ equals that of $`C_{m+2}`$, and $`F(\pm1)=C_{m+2}(\pm1)`$.

The consecutive interlacing and leading coefficients give the first partial-fraction expansion below. Two-step interlacing gives the second after replacing each positive root by its square and canceling any common factor $`z`$:

```math
\frac{Q}{P}=\sum_p\frac{q_p}{z-p},\quad q_p>0,\quad
q_p=q_{-p},\quad \sum_p q_p=1/m;
\qquad
\frac{R}{P}=\sum_{p>0}\frac{d_p}{z^2-p^2},\quad d_p>0,\quad
\sum_{p>0}d_p=\frac{1}{m(m-1)} .
```

Here $`p`$ ranges over roots of $`P`$, and the right summation uses just the positive ones. The residue signs are positive because an interlacing numerator of degree one less with positive leading coefficient has the same sign as the denominator derivative at every pole. The total masses follow by comparing the leading terms at infinity.

## Sign comparison for $`m\ge128`$

By parity it suffices to check a nonnegative zero $`r`$ of $`C_{m+1}`$. Put $`D_0=1-r^2>0`$ and $`S=\sum_p(r-p)^{-2}`$. Strict interlacing gives $`P(r)\ne0`$. Since $`C_{m+1}/P=D P'/P+2z`$ vanishes at $`r`$, logarithmic differentiation gives

```math
\frac{C_{m+2}(r)}{D(r)P(r)}
=\left(\frac{C_{m+1}}{P}\right)'(r)
=D_0 S+2+\frac{4r^2}{D_0}. \qquad (1)
```

To obtain the same sign for $`F`$ and $`C_{m+2}`$, it is enough to show that (1) strictly exceeds $`a+5mr\,Q(r)/P(r)+c(r)R(r)/P(r)`$.

First, $`S\ge m-1`$. For any pair $`\pm p`$ of roots of $`P`$, the sum of the two reciprocal squares is $`2(r^2+p^2)/(r^2-p^2)^2\ge2`$, because $`r^2,p^2\le1`$; a root at zero, if present, contributes at least one.

**Inner range $`0\le r^2\le1/2`$.** Let $`t=mq_0`$ if the zero pole is present, and $`t=0`$ otherwise. Paired nonzero residues have total mass $`(1-t)/m`$ and square-sum at most $`(1-t)^2/(2m^2)`$. Cauchy–Schwarz therefore bounds

```math
5mr\,Q(r)/P(r)\le 5t+\frac52(1-t)\sqrt S\le \frac52\sqrt S .
```

The contribution $`5t`$ is the central pole after multiplication by $`r`$; at $`r=0`$ it does not occur. For the other ratio, $`1/|(r-p)(r+p)|`$ is at most $`\tfrac12[(r-p)^{-2}+(r+p)^{-2}]`$, so

```math
|R(r)/P(r)|\le \frac{S}{2m(m-1)} .
```

On $`0\le u=r^2\le1/2`$, we have $`|c(r)|\le m^2|3u-1|+8/3`$, and thus

```math
D_0-\frac{|c(r)|}{2m(m-1)}
\ge \frac14-\frac1{4(m-1)}-\frac4{3m(m-1)}
>\frac{49}{200}.
```

The first inequality follows by taking the minimum of the two affine pieces in $`u`$; it occurs at $`u=1/2`$. As $`S\ge127`$,

```math
(49/200)S-\frac52\sqrt S>\frac73=a-2
```

(the quadratic in $`\sqrt S`$ increases throughout this range, and its value at $`\sqrt{127}`$ already exceeds $`7/3`$). This proves the sign comparison in the inner range.

**Outer range $`1/2\le r^2<1`$.** Here $`c(r)>0`$ and $`c(r)\le 2m^2r^2`$. If there is no positive root $`p<r`$, all paired terms in $`Q/P`$ are negative and all terms in $`R/P`$ are negative. The right side is at most $`a+5`$, whereas (1) is at least $`2+4r\sqrt{m-1}>a+5`$.

Otherwise let $`\delta=\min_{0<p<r}(r-p)`$, so $`r/\delta\ge1`$. Omit negative pairs from both ratios; for $`0<p<r`$, one has $`(r-p)^{-1}\le\delta^{-1}`$ and $`(r+p)^{-1}\le r^{-1}`$. The central residue, if present, only contributes $`5t`$ and can be absorbed in $`(5/2)(r/\delta+1)`$. Hence

```math
5mr\,Q(r)/P(r)\le\frac52(r/\delta+1),\qquad
c(r)R(r)/P(r)\le\frac{m}{m-1}(r/\delta+1),
```

using $`1/(r^2-p^2)=[1/(r-p)+1/(r+p)]/(2r)`$. In particular the sum of these bounds is at most $`3.6(r/\delta+1)`$.
On the other hand, keep the pole giving $`\delta`$ separately, omit its negative partner, and use the reciprocal-square bound on all remaining pairs. This gives $`S\ge\delta^{-2}+m-3`$. The arithmetic–geometric mean inequality applied twice now gives

```math
D_0 S+2+4r^2/D_0
\ge
3.6\,r/\delta+2+2r\sqrt{0.4(m-3)}
\ge
3.6\,r/\delta+12>
a+3.6(r/\delta+1).
```

The first application uses nine tenths of the $`\delta^{-2}`$ term and nine tenths of the $`4r^2/D_0`$ term. The second uses the remaining $`0.4r^2/D_0`$ and the $`D_0(m-3)`$ term. This completes the outer comparison.

At every root of $`C_{m+1}`$ the sign of $`F`$ now agrees with that of $`C_{m+2}`$. Their signs also agree at both endpoints. Consequently $`F`$ changes sign across all $`n-1`$ disjoint intervals cut out by these roots in $`(-1,1)`$. Its degree is at most $`n-1`$, so these are all its roots and are simple. Inverting the Cayley transform sends them to distinct negative roots of $`W_{n,n-4}`$.

## Exact finite bridge

For $`n=4`$ the polynomial is 1. For $`n=5`$, $`W=x^4+10x^3+20x^2+10x+1=x^2((x+x^{-1})^2+10(x+x^{-1})+18)`$; the two roots $`-5\pm\sqrt7`$ of the quadratic are strictly less than $`-2`$, giving four different negative roots of $`W`$.

For every $`6\le n\le129`$, the included certificate lists $`\lfloor(n-1)/2\rfloor`$ strictly decreasing rational test points in $`(-1,0)`$, at which the signs of $`6W`$ alternate starting with a negative sign (at 0 the sign is positive). This supplies that many distinct roots in $`(-1,0)`$. Palindromicity gives their reciprocals in $`(-\infty,-1)`$, and for even $`n`$ the odd degree supplies the root $`-1`$. The degree bound again proves exactness and simplicity. [The independent verifier](checks/west-n-minus-4-verify.py) reconstructs the Eulerian polynomials and evaluates each test point using integer arithmetic, with no numerical root evaluations or unproven case omissions.

## Prior work and what is new

- Zhang–Kitaev, arXiv:2503.22067v3, Theorem 2: the Eulerian-polynomial formula for $`W_{n,n-4}`$ used as input; §6 records the real-rootedness question as open.
- Real-rootedness on the $`n-2`$ diagonal: Brändén, and P. B. Zhang, arXiv:1408.4235. On the $`n-3`$ diagonal: S.-M. Ma, arXiv:2611.37621v1, §4; the Cayley-transform operators and the two-step interlacing (Corollary 3.4 there) used above come from that paper. Ma's paper does not treat $`n-4`$.
- **What is new:** real-rootedness (with simple roots) of $`W_{n,n-4}`$ for every $`n`$, via the residue comparison for $`n\ge130`$ and an exact sign certificate for $`6\le n\le129`$. No earlier proof was found (verification campaign search, 2026-12).

## Reproducibility

The finite bridge is `THEOREM-CRITICAL` for the paper proof and is kernel-checked in Lean. From the repository root: `python3 results/enumerative-combinatorics/wave-56-7-real-rooted-n-minus-4-stack-sortable/checks/west-n-minus-4-verify.py` (standard library, under 1 s; prints `All 124 finite bridge indices 6–129 verified with 4092 exact sign points.`), and, from `formalization/`, `python3 ../results/enumerative-combinatorics/wave-56-7-real-rooted-n-minus-4-stack-sortable/checks/replay-lean-finite.py KiwiLean/Wave56_7FiniteHybrid.lean ../results/enumerative-combinatorics/wave-56-7-real-rooted-n-minus-4-stack-sortable/checks/west-n-minus-4-sign-certificate.txt` (prints `WestFiniteCheck replay passed for 124 rows and 4092 exact dyadic signs.`). The Lean replay is described in [`checks/LEAN-REPLAY.md`](checks/LEAN-REPLAY.md).
