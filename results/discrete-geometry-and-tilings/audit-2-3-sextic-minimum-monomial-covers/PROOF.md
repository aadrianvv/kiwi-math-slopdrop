> **ID:** `Audit 2.3` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2010
> **Target / Source:** [Merino et al. (2010), Conj. 5.6 degree-6 clause (arXiv:1008.2031)](https://arxiv.org/abs/1008.2031)
> **Verification Status:** ✅ Ranked claim checked in Lean 4 · [exact scope and replay](../../../formalization/SCOPES.md)
> **Scope & Prior-Work Credit:** Merino et al. (2010) prove f=f̄ for ≤3 variables (all degrees) and 4 variables in degree ≤6, so degree 6 with n≤4 was known (also Geramita–Gregory–Roberts 1986 for n=3, Merino–Antonio 2022 for n=4); the colour-class construction and its necklace count are Merino–Antonio Props. 2.1, 3.7–3.8. Retained scope: optimality of the colour-1 class in degree 6 for every n (new for n≥5); other degrees remain open.
> **Epistemic Status:** AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened and kernel-checked in Lean 4. Peer review remains open.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/audit-2-3.md)

---

# Minimum sextic monomial covers: all numbers of variables

**Wave 49.2 upgrade (theorem).** For every integer $`n\ge1`$, the minimum number $`\tau_{6,n}`$ of sextic monomials whose divisors include all quintic monomials in $`n`$ variables is the number of degree-six monomials of color 1, with color $`\sum_i i e_i\bmod n`$. Equivalently, it is the aperiodic binary necklace count with 6 beads of one color and $`n`$ of the other. This answers exactly the degree-6 case, for all $`n`$, of [Merino–Noble–Ramírez-Ibáñez–Villarroel, Conjecture 5.6](https://arxiv.org/abs/1008.2031) (2010 preprint) and [Merino–Antonio, Conjecture 3.4](https://morfismos.cinvestav.mx/sites/default/files/Upload/vol26-n1-2.pdf). The standard construction and its necklace identity are prior (Merino–Antonio, Proposition 3.8); optimality for all sextic residue classes is the contribution. The conjecture in other degrees is not addressed.

## Statement

**Setup and notation.** Fix $`n\ge1`$ and variables $`x_0,\dots,x_{n-1}`$. For a monomial
$`m=\prod_i x_i^{e_i}`$ its *colour* is $`\varrho(m)=\sum_i i\,e_i \bmod n`$ (the
"standard colouring" of Merino et al.). A set $`\mathcal C`$ of degree-6 monomials
(*sextics*) is a *cover* if every degree-5 monomial (*quintic*) divides some member of
$`\mathcal C`$. Let $`\tau_{6,n}`$ be the least size of a cover; in the notation of
[Merino–Noble–Ramírez-Ibáñez–Villarroel](https://arxiv.org/abs/1008.2031) this is
$`f(6,n)`$ (the least number of degree-6 monomials of a pure multicomplex of degree 6 that
contains every monomial of degree 5 in $`n`$ indeterminates), and in Geramita–Gregory–Roberts
(1986) it is $`\tau_n(6)`$. Let $`\bar f(6,n)`$ be the least size of a colour class among
the sextics, and let

```math
L_2(6,n)=\frac1{n+6}\sum_{k\mid\gcd(6,n)}\mu(k)\binom{(n+6)/k}{6/k}
```

be the number of aperiodic binary necklaces with 6 black and $`n`$ white beads.
Merino et al. (arXiv:1008.2031v2, §5.1) state:

> **Conjecture 5.6.** $`f(r,d)=\bar f(r,d)=L_2(r,d)`$.

(The bar on the middle term is lost in the arXiv text extraction; it is the minimum
colour-class size defined just before Proposition 5.3.) The equality
$`\bar f(r,d)=L_2(r,d)`$, with the colour class of $`1`$ always a smallest class, is
Merino–Antonio, Propositions 3.7–3.8 (Morfismos 26 (2022)); the cover property of every
colour class is their Proposition 2.1 (each quintic $`m`$ has exactly one multiple
$`mx_k`$ of each colour, and they are pairwise distinct).

**Theorem.** For every $`n\ge1`$, $`\tau_{6,n}=T(n)`$, where $`T(n)`$ is the number of
sextics of colour 1. Consequently $`f(6,n)=\bar f(6,n)=L_2(6,n)`$, i.e. Conjecture 5.6
holds for $`r=6`$ and every number $`d=n`$ of variables.

*Proof of "consequently".* The colour-1 class is a cover, so
$`\tau_{6,n}\le\bar f(6,n)\le T(n)`$; the Theorem gives equality throughout, and
$`T(n)=L_2(6,n)`$ is Merino–Antonio Proposition 3.8 (recomputed for $`n\le40`$ in
[`checks/sextic_charge_identities.py`](checks/sextic_charge_identities.py)).

**Type notation.** The *type* of a monomial is the partition formed by its nonzero
exponents, written as a word: e.g. $`x_0^3x_1^2x_4`$ has type $`321`$. Quintic types are
$`11111,2111,221,311,32,41,5`$; sextic types are
$`111111,21111,2211,222,3111,321,33,411,42,51,6`$. For a cover $`\mathcal C`$ and a quintic
$`m`$, $`s(m)=|\{M\in\mathcal C: m\mid M\}|-1\ge0`$ is its *surplus*.

## 1. Old fractional bound and exact accounting

Let $`\mathcal C`$ be any integral cover. For each quintic $`m`$, let $`s(m)\ge0`$ be the number of covering sextics containing it minus 1. Use the old Wave 49 dual weights (a feasible solution of the dual of the covering LP), multiplied by 144:

| Quintic exponent type | 11111 | 2111 | 221 | 311 | 32 | 41 | 5 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $`w(m)`$ | 24 | 30 | 42 | 38 | 64 | 53 | 91 |

A sextic has normalized weight $`\sum_{m\mid M,\;\deg m=5}w(m)\le144`$. The only positive slacks $`144-\sum_{m\mid M,\deg m=5}w(m)`$ by type are $`222:18`$, $`33:16`$, $`42:27`$, and $`6:53`$. Let $`N_b`$ be the number of chosen sextics of type $`b`$; let $`S_b`$ be the sum of $`s(m)`$ over quintics of type $`b`$. Write

```math
L(n)=\frac{n(n+6)(n^3+9n^2+31n+24)}{720}.
```

This is $`1/144`$ times the sum of all quintic weights, by counting each given type as a falling factorial divided by the factorials of its repeated parts. This calculation holds even for $`n<6`$ with absent types counted as zero. Consequently

```math
144(|\mathcal C|-L(n))
=18N_{222}+16N_{33}+27N_{42}+53N_6+\sum_b w_bS_b. \qquad (1)
```

Indeed, summing $`w(m)`$ over all pairs $`(m,M)`$ with $`M\in\mathcal C`$ and $`m\mid M`$ in two ways gives
$`\sum_{M\in\mathcal C}\big(144-\mathrm{slack}(M)\big)=\sum_m w(m)\,(1+s(m))=144L(n)+\sum_b w_bS_b`$,
which rearranges to (1); here $`w_b`$ is the weight of quintic type $`b`$ and $`N_b`$, $`S_b`$ are as above.
Unlike a disjoint cover argument, (1) keeps explicit account of all overlaps.

## 2. Three integer defect inequalities

Use $`X_{b,i}`$ when counting chosen type-$`b`$ sextics with their **unique largest** exponent on $`i`$. All uses below of this notation are for types $`6,51,42,411,321,3111`$, which have unique largest exponent. Use $`X_{33,i}`$ instead to count chosen type-33 sextics containing $`i`$, so $`\sum_i X_{33,i}=2N_{33}`$. Likewise $`S_{b,i}`$ sums the surplus over quintics of type $`b`$ with unique largest exponent on $`i`$ when $`b=5,41,32,311`$.

**Variable parity, for odd $`n`$.** At a variable $`i`$, the quintics $`x_i^5`$ and $`x_i^4x_j`$ give the coverage equations

```math
1+S_{5,i}=X_{6,i}+X_{51,i},\qquad
n-1+S_{41,i}=X_{51,i}+2X_{411,i}+X_{42,i}.
```

Subtract. Since $`n-2`$ is odd, at least one of $`X_{42,i},X_{6,i},S_{41,i},S_{5,i}`$ is nonzero. On summing over $`i`$,

```math
n\le N_{42}+N_6+S_{41}+S_5. \qquad (2)
```

**Pair parity, for odd $`n`$.** Fix distinct $`i,j`$. Let $`A`$ count chosen sextics $`x_i^3x_j^2x_k`$ with $`k\notin\{i,j\}`$, and define $`A'`$ by exchanging $`i,j`$. Let $`D`$ count chosen type-42 sextics supported on $`\{i,j\}`$, and $`B`$ count chosen type-222 sextics containing that pair. Let $`U`$ be the sum of the two surpluses of $`x_i^3x_j^2,x_j^3x_i^2`$, and $`V`$ the total surplus over the $`n-2`$ type-221 quintics $`x_i^2 x_j^2 x_k`$. The first two quintics give

```math
2+U=A+A'+D+2\mathbf1_{x_i^3x_j^3\in\mathcal C}.
```

The other quintics give $`n-2+V=A+A'+B+2E`$, where $`E`$ counts chosen type-2211 sextics with exponent 2 at both $`i,j`$. Subtraction modulo 2 gives $`D+B+U+V`$ odd. Each 222 monomial is counted at three pairs. Summing,

```math
\binom{n}{2}\le N_{42}+3N_{222}+S_{32}+S_{221}. \qquad (3)
```

**Variable mod 3, for $`3\nmid n`$.** In addition to the two equations for (2), the type-32 and type-311 quintics with largest exponent on $`i`$ give

```math
\begin{split}
n-1+S_{32,i}&=X_{42,i}+X_{33,i}+X_{321,i},\\
\binom{n-1}{2}+S_{311,i}&=X_{411,i}+X_{321,i}+3X_{3111,i}.
\end{split}
```

Eliminating $`X_{51,i},X_{411,i},X_{321,i}`$ gives

```math
6X_{3111,i}=n^2-6n+6+2S_{311,i}-S_{41,i}+S_{5,i}
-2S_{32,i}-X_{6,i}+2X_{33,i}+3X_{42,i}.
```

The first term $`n^2-6n+6`$ is 1 modulo 3. Therefore $`X_{6,i},X_{33,i},S_{311,i},S_{41,i},S_{5,i},S_{32,i}`$ cannot all be zero. Summing,

```math
n\le N_6+2N_{33}+S_{311}+S_{41}+S_5+S_{32}. \qquad (4)
```

## 3. Combining the charges and rounding

Let $`I=\mathbf1_{2\nmid n}`$, and $`J=\mathbf1_{3\nmid n}`$. Add $`21I`$ times (2), $`6I`$ times (3), and $`8J`$ times (4). The right-hand side is bounded by the defect budget (1), even with all three inequalities present: charges on $`N_{42},N_{222},N_{33},N_6`$ are at most $`27,18,16,29`$, respectively; charges on $`S_{41},S_5,S_{32},S_{221},S_{311}`$ are at most $`29,29,14,6,8`$, respectively. Thus every cover satisfies

```math
144(|\mathcal C|-L(n))\ge I\big(6\tbinom{n}{2}+21n\big)+8Jn. \qquad (5)
```

Now let $`T(n)`$ be the size of the color-1 class. Every quintic has exactly one multiple in the class, so all surpluses there vanish. Count its positive-slack sextics as follows.

- **Type 33:** If $`3\mid n`$, there are none. Otherwise the equation $`3(i+j)=1\bmod n`$ fixes the sum $`i+j`$, giving $`n/2`$ distinct unordered pairs if $`n`$ is even (the fixed sum is odd), and $`(n-1)/2`$ if $`n`$ is odd (one diagonal solution is excluded). Hence $`N_{33}=J(n-I)/2`$.
- **Type 6:** The equation $`6i=1\bmod n`$ has one solution when $`I=J=1`$, and none otherwise. Hence $`N_6=IJ`$.
- **Types 42 and 222:** For even $`n`$ both are absent. For odd $`n`$, each $`i`$ has exactly one solution $`j`$ of $`4i+2j=1\bmod n`$; it equals $`i`$ just when $`6i=1`$. Thus $`N_{42}=I(n-J)`$. For each unordered pair $`\{i,j\}`$ of distinct indices, the equation $`2(i+j+k)=1\bmod n`$ has exactly one solution $`k`$. When $`k`$ belongs to that pair this gives a 42 sextic, and otherwise it gives a 222 sextic with each of its three pairs counted once. Thus $`3N_{222}+N_{42}=I\binom n2`$.

Using these values in (1),

```math
144(T(n)-L(n))=I\big(6\tbinom n2+21n\big)+8Jn+24IJ.
```

Comparison with (5) gives $`|\mathcal C|\ge T(n)-IJ/6`$. Since both sizes are integers, $`|\mathcal C|\ge T(n)`$, completing the proof.

## Prior work and what is new

- **Problem and conjecture.** $`\tau_d(n)`$ (here $`\tau_{6,n}`$) was introduced by
  A. V. Geramita, D. Gregory and L. Roberts, *Monomial ideals and points in projective
  space*, J. Pure Appl. Algebra 40 (1986) 33–62, who computed it for degree 3 (all $`n`$)
  and for 3 variables (all degrees) (as recorded in Merino–Antonio, Theorem 3.1; the 1986
  paper was not re-opened). Independently C. Merino, S. D. Noble, M. Ramírez-Ibáñez and
  R. Villarroel-Flores, *On the structure of the $`h`$-vector of a paving matroid*
  ([arXiv:1008.2031](https://arxiv.org/abs/1008.2031); Eur. J. Combin. 33 (2012) 1787–1799)
  defined $`f(r,d)`$, stated Conjecture 5.6, proved it for $`\gcd(r,d+r)=1`$ in the form
  $`\bar f=L_2`$ (Theorem 5.5), and report $`f=\bar f`$ for $`d\le3`$ (all $`r`$) and for
  $`d=4`$, $`r\le6`$ (§6). Hence the degree-6 statement was already known for $`n\le4`$.
- **Construction and count.** That every colour class is a cover with pairwise disjoint
  quintic shadows, that the colour-1 class is a smallest class, and that its size is
  $`L_2(6,n)`$: C. Merino and P. Antonio, *On an algebraic invariant for monomials*,
  Morfismos 26 (2022) 15–33, Proposition 2.1 and Propositions 3.7–3.8 (the latter resting
  on Elashvili–Jibladze–Pataraia, J. Algebraic Combin. 10 (1999)). The same paper proves
  Conjecture 3.4 (= Conjecture 5.6) for degree 4 (all $`n`$), for 4 variables with even
  degree, and for degree 5 with $`n`$ odd.
- **Method.** Lower bounds for monomial covering numbers via linear programming duality go
  back at least to Hulett and Will (J. Pure Appl. Algebra 138 (1999)) for the related
  covering numbers $`\rho_n`$ (as described in Babcock–Van Tuyl,
  [arXiv:1109.5847](https://arxiv.org/abs/1109.5847); not re-opened). The integer
  parity/mod-3 defect inequalities combined with an explicit dual solution, which close
  the integrality gap exactly in degree 6 for every $`n`$, are not found in the sources
  above.
- **What is new here.** The lower bound $`\tau_{6,n}\ge T(n)`$ for every $`n`$, hence the
  degree-6 case of Conjecture 5.6 for all $`n\ge5`$ (new) and a uniform proof for
  $`n\le4`$ (known). Searches (arXiv, the web, Babcock–Van Tuyl and Machacek
  [arXiv:2010.11112](https://arxiv.org/abs/2010.11112) as citing literature) found no
  earlier proof of the degree-6 case for general $`n`$; this is a negative search result,
  not a priority certificate. The 2022 paper observes that full symmetry
  $`\tau_{d,n}=\tau_{n,d}`$ would follow from the general conjecture; no such symmetry is
  assumed here.

## Reproducibility

The proof above is general and analytic and uses **no computation**; nothing in it
depends on the MILP screen. Both scripts are **SANITY-ONLY**; commands and expected output
are in [`checks/REPLAY.md`](checks/REPLAY.md).

- [`checks/sextic_charge_identities.py`](checks/sextic_charge_identities.py) (standard
  library, added in the verification campaign): recomputes the slack table, $`L(n)`$,
  $`T(n)=L_2(6,n)`$ and the identity for $`144(T-L)`$ with the slack-type counts for
  $`n\le40`$; checks identity (1) and inequalities (2)–(5) on random covers for
  $`n\le8`$; and finds the exact minimum cover by branch and bound for $`n\le3`$.
- [`checks/covers-sextic-screen.py`](checks/covers-sextic-screen.py) (exploratory,
  `scipy.optimize.milp`, floating point): asks HiGHS for a cover of size $`T(n)-1`$; it
  reports infeasibility for $`n=4,5,6,7`$. Its optional third argument restricts the
  search to a neighbourhood and is explicitly not a nonexistence proof.

## Lean ranked closure

[`audit_2_3_ranked_closure`](../../../formalization/KiwiLean/Audit2_3Closure.lean)
proves the complete ranked statement for every positive `n`: the minimum over all
actual finite degree-six monomial covers equals the smallest residue-colour class,
the explicit colour-one class, and the integer Möbius formula `L2 n`. Lean uses
`Sym (ZMod n) 6` for monomials and literal multiset containment for divisibility;
the weighted-incidence lower bound, parity/mod-three defects, colour count, and
Möbius arithmetic are local proofs. No external necklace theorem or computation is
a premise.

From `formalization/`, run `./replays/check-audit2-3-cold.sh`. The strict 16-module
cold replay passed with source hashes, warnings as errors, `--error=hasSorry`, and
28 axiom reports using only `propext`, `Classical.choice`, and `Quot.sound`. See
[the scope and verification record](../../../formalization/AUDIT2-3-SCOPE.md).

