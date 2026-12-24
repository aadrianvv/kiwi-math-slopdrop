> **ID:** `Wave 57.7` · **Category:** Result on Externally Posed Problem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2025
> **Target / Source:** [MathOverflow 501319](https://mathoverflow.net/q/501319)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** The zero characterization ($`O(n)=0`$ iff $`n\equiv2\pmod4`$ and $`n\ne ab+bc+ca`$) and finiteness of the zeros are also proved in Lean in the Left to Solve record mo-501319 (reduction PR #177295 opened 2 Dec 2026, merged 5 Dec; record closed 9 Dec 2026). The $`(m,p)=(-1,1)`$ column generating function is Peter Taylor's MathOverflow comment of 28 Sep 2026. Retained: the explicit parity-filtered representation formula (through Bringmann–Lovejoy's overpartition rank theorem), the exact 16-or-17 count via Borwein–Choi, and the general $`(m,p)`$ column formulas.
> **Independent overlapping work.** This result was also obtained independently by the Left to Solve project ([Lean record mo-501319](https://lefttosolve.com/p/mo-501319)). The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-57-7.md)

---

# Granvik's odd-column row sums have sixteen or seventeen zeros

**Source:** [Mats Granvik, MathOverflow 501319](https://mathoverflow.net/q/501319), October 2025, including the September 2026 symbolic-formula edit.
Use the array and summation convention of the code and samples: T(n,1)=[n=1]
and include every odd k≤n, including the odd diagonal. (The printed base
case and floor cutoff do not match those samples.)

**Theorem.** Let O(n) be the odd-column row sum, τ(n) the number of positive
divisors, and R(n) the number of ordered positive triples (a,b,c) with
a≡b mod 2 and ab+bc+ca=n. Then

```math
O(n)=\mathbf1_{n\ \mathrm{odd}}\tau(n)
-\mathbf1_{4\mid n}\tau(n/4)+(-1)^{n+1}R(n).
```

Thus O(n)=0 **if and only if** n≡2 mod 4 and n has no positive
representation ab+bc+ca. The implication in the first source question,
without the residue restriction, fails at 1 and 4. The finiteness question
has an unconditional affirmative answer: the zeros consist of the sixteen
indices in the question, and possibly one additional index exceeding
10^11. Under GRH there is no additional index. This is a result about the
row sums, not a resolution of the possible extra idoneal number or of GRH.

## 1. Identify the row sum with an overpartition rank difference

Write D(q)=Σ_{j≥1}q^j/(1−q^j), and use the Pochhammer notation below.
At (m,p)=(-1,1), Peter Taylor's column recurrence, summed by the
Gaussian binomial identity in §4, gives the array generating function
at general column variable y as

```math
\sum_{n,k\ge 1}T(n,k)q^n y^k
=\sum_{j\ge 1}(yq)^j(q;q)_{j-1}/(yq;q)_j.
```

At y=1 this is D(q); at y=−1 it is
S(q)=Σ_{j≥1}(-q)^j(q;q)_{j-1}/(-q;q)_j.
Therefore the odd-column generating function is (D−S)/2.

Let $`\bar f(q)`$ be the signed generating function of overpartitions
by Dyson rank (largest part minus the number of parts), with empty term 1.
For each size i below the largest part j, the signed multiplicity
factor is 1+2Σ_{r≥1}(-q^i)^r=(1−q^i)/(1+q^i): there are two overlining
choices if the multiplicity is positive. For j the multiplicity must
be positive and the sign of the largest part contributes (-1)^j,
making its factor -2(-q)^j/(1+q^j). Thus $`\bar f(q)=1-2S(q)`$.
By [Bringmann–Lovejoy, Theorem 1.1(i)](https://arxiv.org/abs/0712.0631),

```math
\bar f(-q)=-16\mathcal H(q)-\tfrac13\Theta(q)^3,
```

where $`\mathcal H(q)=-1/12+\sum_{n\ge 1}H(n)q^n`$ is the
Hurwitz class-number series and $`\Theta(q)=\sum_{r\in\mathbb Z}q^{r^2}`$.
Writing r_3(n) for the coefficient of q^n in $`\Theta(q)^3`$, this proves

```math
O(n)=\tfrac12\tau(n)+(-1)^{n+1}\bigl(4H(n)+r_3(n)/12\bigr),\qquad n\ge 1.
```

## 2. Convert the class-number expression into the parity-restricted count

Let T_3(n) count all ordered positive triples of the indicated form,
and A(n) count those with all three entries of the same parity.
By permutation symmetry, a mixed-parity triple contributes exactly
one equal-parity unordered pair of its positions, versus three for a
same-parity triple; consequently 3R(n)=T_3(n)+2A(n).

For reference two elementary counts of reduced forms are

```math
H(n)=A(n)/3\quad(n\text{ odd}),\qquad
H(4m)=\tfrac12\tau(m)+T_3(m)/3\quad(m\ge 1).
```

Indeed, for odd n a positive odd middle coefficient B of a reduced
form of discriminant −n corresponds to the sorted odd triple r≥s≥t>0
by (A_form,B,C_form)=((s+t)/2,t,(r+t)/2). This exhausts the forms:
when n≡3 mod 4 the middle coefficient is odd, and when n≡1 mod 4
both sides vanish. In discriminant −4m, a positive even B gives
(A_form,B,C_form)=(s+t,2t,r+t) with r≥s≥t>0 unrestricted. The inverse
is read off from the three coefficients; the inequalities |B|≤A_form≤C_form
give the ordering. In both parametrizations, all distinct entries give
two reduced forms (the signs of B) and six ordered triples. Exactly two
equal give one form and three ordered triples, because the reduction
symmetry fixes the sign convention on the boundary. All equal gives
the hexagonal form with Hurwitz weight 1/3 and one ordered triple.
In the even-discriminant parametrization the remaining diagonal forms
have A_form C_form=m, with A_form≤C_form: distinct factor pairs give
one form each and square factor pairs weight 1/2, totaling τ(m)/2.

The [Andrews–Crandall representation formula, e.g. Mortenson Theorem 1.2 and Corollaries 6.3–6.4](https://arxiv.org/abs/1702.01627)
gives

```math
r_3(n)/12=
\begin{cases}
\tau(n)/2+(T_3(n)-2A(n))/3,& n\text{ odd},\\
(3-k)\tau(u)/2+(T_3(n)-2A(n))/3,& n=2^k u,\ k\ge 1,\ u\text{ odd}.
\end{cases}
```

To see the parity sign, the sum of (-1)^{a+b+c} over triples is
T_3−2A when n is odd (mixed has two odds), and 2A−T_3 when n is
even (mixed has one odd); the representation formula applies opposite
signs in those two cases.

For odd n substitution gives O(n)=τ(n)+(T_3+2A)/3.
For k=1, H(n)=0, A(n)=0, so O(n)=−R(n).
For k≥2, A(n)=T_3(n/4), and the even-discriminant identity gives
4H(n)=2τ(n/4)+4A(n)/3. Substitution then gives
O(n)=−τ(n/4)−(T_3+2A)/3. This proves the claimed formula for all n.

## 3. Zeros and novelty boundaries

For odd n the expression is positive; for multiples of 4 it is
negative. For n≡2 mod 4, every positive representation has a pair
of equal parity, so at least one ordering is counted by R(n).
Therefore zero is equivalent to nonrepresentation in that residue
class. The [Borwein–Choi theorem](https://doi.org/10.1080/10586458.2000.10504642)
bounds the exceptions to positive representability by nineteen, gives
the eighteen small exceptions, and excludes the possible nineteenth
under GRH. All odd n>1 are represented by (1,1,(n−1)/2); all
multiples of four ≥8 are represented by (2,2,(n−4)/4). Hence the only
exceptions to representability outside the required class are 1 and 4.
The zero list follows, with the possible extra index strictly above
10^11.

Taylor's fixed-parameter columns, Granvik's computed zero list and
total-row divisor observation, Bringmann–Lovejoy's formula, and the
representation results of Andrews–Crandall and Borwein–Choi are prior.
The new bridge is the exact relation of the odd-column sequence to
Dyson's overpartition rank and the resulting coefficient/zero criterion.
Indexed searches for the question, the sequence, the rank difference,
and public Lean and GitHub sources found no earlier proof of that bridge.
The recurrence and representation counts also agree through n=2,000;
that replay corroborates rather than replaces the proof.

### Prior work and what is new (verification campaign)

- **Zero characterization, parallel work.** The Left to Solve record [mo-501319](https://lefttosolve.com/p/mo-501319) formalizes the source's two questions in Lean. Its reduction R1 (pull request #177295, opened 2 Dec 2026, merged 5 Dec 2026) splits them into H1, $`O(n)=0\iff n\equiv2\pmod 4\wedge n`$ not represented, and H2, finiteness of the non-represented $`n\equiv2\pmod4`$. Both are recorded as proved, and the record was closed on 9 Dec 2026. That record gives no explicit formula for $`O(n)`$.
- **Array interpretation.** M. Martinez Jaime's comment of 27 Nov 2026 in [OEIS A389524](https://oeis.org/A389524) identifies $`T(n,k)`$ as $`\sum(-1)^{m-1}s`$ over partitions of $`n`$ into $`m`$ distinct parts with largest part $`k`$ and smallest part $`s`$, and proves the row-sum divisor conjecture. It does not treat the odd-column sums.
- **Representation results.** The 18 small non-represented numbers, at most one more (above $`10^{11}`$), and none under GRH are J. M. Borwein and K.-K. S. Choi, Experiment. Math. 9 (2000) 153–158 (OEIS A025052). The identity for $`r_3`$ is E. T. Mortenson, Bull. London Math. Soc. 49 (2017) 770–783, Theorem 1.2 and Corollaries 6.3–6.4 (after Andrews and Crandall). The overpartition identity is K. Bringmann and J. Lovejoy, *Overpartitions and class numbers of binary quadratic forms*, arXiv:0712.0631, Theorem 1.1(i). Its coefficients $`1,2,-4,8,-10,\dots`$ are OEIS A153181.
- **New here:** the identity $`O(n)=\tau(n)/2+\alpha(n)/4`$ with the overpartition rank difference $`\alpha`$, and the resulting closed formula $`O(n)=\mathbf1_{n\text{ odd}}\tau(n)-\mathbf1_{4\mid n}\tau(n/4)+(-1)^{n+1}R(n)`$. This formula proves the zero criterion directly and, with Borwein–Choi, gives exactly 16 or 17 zeros (exactly 16 under GRH). Also new: the general $`(m,p)`$ column and bivariate generating functions and the column asymptotics of §4.

*Sanity check (verification campaign, not bundled; the proof uses no computation).* $`O(n)`$ was computed from the recurrence for $`n\le1500`$. It agrees with the closed formula and with $`\tfrac12\tau(n)+(-1)^{n+1}(4H(n)+r_3(n)/12)`$ (Hurwitz class numbers from reduced forms) for every $`n`$, and its zeros up to 1500 are exactly the 16 listed. The column and bivariate generating functions of §4 match the recurrence symbolically in $`m,p`$ for $`n,k\le9`$ and $`n,k\le6`$. The column asymptotic was checked numerically at $`n=3000`$ for $`(m,p)=(1,1),(2,3)`$, $`2\le k\le5`$ (ratios $`1-O(1/n)`$). The packet's own replay (agreement through $`n=2000`$) is not bundled.

## 4. Symbolic formulas for the edit's two-parameter array

Let $`T(n,1)=[n=1]`$, $`T(n,k)=0`$ for $`n<k`$, and let $`T(n,k)`$, $`n\ge k>1`$, be given by
the posted code with coefficients $`p`$ on the preceding column and $`m`$ on
the current column. Write $`x`$ for the row variable, $`y`$ for the column
variable, $`d=1-(m+1)x`$, and $`(a;x)_r=\prod_{i=0}^{r-1}(1-ax^i)`$.
For every $`k\ge 1`$,

```math
\sum_n T(n,k)x^n = x^k\left[
\sum_{j=2}^{k}\frac{p^{k-j}(x^j;x)_{k-j}}{d^{\,k-j+1}}
+\frac{p^{k-1}(x;x)_{k-1}}{d^{\,k-1}}
\right].
```

In particular this gives the requested odd columns by taking $`k=2j-1`$.
The entire array has bivariate generating function

```math
\sum_{n,k\ge 1}T(n,k)x^ny^k
=\frac{yx}{d}\sum_{r\ge 0}
\left(\frac{pyx}{d}\right)^r
(x;x)_r\left(\frac{1}{(yx;x)_{r+1}}+d-1\right).
```

For generic $`m,p`$, the pole of column $`k\ge 2`$ at $`x=1/(1+m)`$
has exact order $`k-1`$. For fixed real $`m>0`$ and $`p>0`$, putting $`\lambda=1+m`$,
its coefficient as $`n\to\infty`$ at fixed $`k\ge 2`$ is asymptotic to

```math
\frac{\lambda^{n-k}n^{k-2}}{(k-2)!}
p^{k-2}(1+p(1-\lambda^{-1}))
\prod_{i=2}^{k-1}(1-\lambda^{-i}).
```

## Proof

With $`F_k=\sum_n T(n,k)x^n`$, the same-column sum contributes
$`mxF_k/(1-x)`$ and the preceding column contributes
$`p(x-x^k)F_{k-1}/(1-x)`$. The lower triangular boundary ensures these
convolutions have no terms of degree below $`k`$. The constant $`1`$ in the
recurrence contributes $`x^k/(1-x)`$. Thus
$`dF_k=x^k+p(x-x^k)F_{k-1}`$, $`k\ge 2`$, with $`F_1=x`$.
Unrolling proves the first formula; the final term is special precisely
because the base column lacks the factor $`1/d`$.

For the bivariate formula put $`r=k-j`$ and sum first over $`j`$. The identity

```math
\sum_{j\ge 1}(yx)^j(x^j;x)_r=\frac{yx(x;x)_r}{(yx;x)_{r+1}}
```

follows by expanding $`1/(t;x)_{r+1}`$: its $`t^s`$ coefficient is
the Gaussian binomial with top $`s+r`$ and bottom $`r`$, by induction in $`r`$.
The $`j=1`$ term would have carried $`1/d`$ if all $`j`$ were uniform, so add its
missing correction, giving exactly the term $`d-1`$ above.
For $`k\ge 2`$ only the $`j=2`$ and the base-column term attain denominator order
$`k-1`$. Their combined numerator after removing $`x^k`$ is
$`p^{k-2}(1+p(1-x))\prod_{i=2}^{k-1}(1-x^i)`$.
Nonvanishing at $`x=1/(1+m)`$ proves the generic pole and, by the binomial
coefficient of the leading pole, the stated asymptotic.
