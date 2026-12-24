# All attainable eventual constants for positive weights

Full proof supplement to the [all-length existence proof](weighted-representations-all-lengths.md). Assume $`d\ge2`$ and an admissible tuple has weights $`b^e`$ for $`e\in B`$, where $`b\ge2`$, $`0\in B`$, $`|B|=d`$, and $`B`$ tiles a finite cyclic group. The notation $`v_\ell`$ denotes the valuation at the prime $`\ell`$.

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/p3a.md)

*Conventions (added in the verification campaign).* $`R_A(n)`$ is the number of **ordered** tuples $`(a_e)_{e\in B}\in A^d`$ with $`\sum_{e\in B}b^ea_e=n`$, for an infinite $`A\subseteq\mathbb Z_{>0}`$, as in the [all-length file](weighted-representations-all-lengths.md). A positive integer $`c`$ is *achievable* (an *attainable eventual constant*) if some such $`A`$ has $`R_A(n)=c`$ for all large $`n`$. The *onset* of $`A`$ is the least $`n_0`$ with $`R_A(n)=c`$ for every $`n\ge n_0`$. In the proofs, "normalized" means $`0\in A`$, i.e. $`A`$ replaced by $`A-\min A`$. The results proved here are:

1. **(Constants.)** the exact criterion below for the set of achievable $`c`$, for every admissible list;
2. **(Onset, scope.)** for every admissible list and every achievable $`c`$, the least onset over all $`A`$ is computable by a finite procedure (Section 5), which also lists all optimal sets; this is a decidability statement, not a formula, and the procedure is not claimed to be practical;
3. **(Onset, three values.)** for $`(1,2,32)`$ and $`c=4,8,16`$ the least onsets over positive sets $`A`$ are exactly $`101,331,201`$, each attained by a unique set. No other onset values are claimed.

This is the precise meaning of "claimed strictly at the quantified archive scope" in the project header.

> **Lean 4 (✅):** The [full P3a replay](../../formalization/p3a-existence/README.md) checks the prescribed-constant criterion in both directions, the least-onset procedure and enumeration of every minimizing set, and all three exact example optima with uniqueness. Lean uses a terminating joint search for Boolean-state certificates or rejection coefficients in place of the written factorization procedure.

## Exact criterion

For $`T\subseteq\mathbb N_0`$ put $`m_j=\#\{(e,t)\in B\times T:e+t=j\}`$. A finite-excess cover has $`m_j\ge1`$ for every $`j\ge0`$ and $`m_j=1`$ eventually. Let

```math
\mathcal E(B)=\left\{\sum_{j\ge0}(m_j-1): T\text{ is a finite-excess cover}\right\}.
```

A positive integer $`c`$ is achievable as the eventual ordered representation count if and only if both conditions hold.

1. For each prime $`p\mid b`$, $`v_p(c)`$ belongs to the $`v_p(b)`$-fold sumset of $`\mathcal E(B)`$.
2. For each prime $`\ell\nmid b`$, $`v_\ell(c)`$ belongs to $`(d-1)\mathbb N_0+d\mathbb N_0`$.

The prescribed valuations can all be realized simultaneously. The finite-excess set is computable as a finite union of progressions with common difference $`d`$.

For $`c=1`$ the criterion forces a cover of excess zero. The digit construction then has exact uniqueness at every nonnegative integer. Thus at the level of coefficient tuples, the eventual-$`1`$ class coincides with the exact-uniqueness class described by [Kiss–Sándor, Theorem 1.1](https://doi.org/10.1016/j.jcta.2025.106007) ([arXiv:2303.09878](https://arxiv.org/abs/2303.09878)).

The sets witnessing the two properties can differ. For $`(1,2)`$, let the normalized set have lowest base-4 block $`\{0,3\}`$ and higher digits in $`\{0,1\}`$. The lowest weighted sums are $`0,3,6,9`$, one in each residue modulo 4, while the higher parts give every nonnegative multiple of 4 once. This set has eventual count 1 beginning at 6 and has no normalized representation at 1.

## 1. Necessity for primes dividing the base

Use the normalization and notation of the all-length proof. The representation generating function is $`P(z)/(1-z)`$, and $`P(1)=c`$. Its factorization has nontorsion part $`\prod_i U(z^{k_i})`$ and torsion part $`\prod_{n>1}\Phi_n(z)^{s_n}`$, where $`s_n\ge0`$ is the order at a primitive $`n`$-th root. Hence

```math
v_p(c)=d\,v_p(U(1))+\sum_{j\ge1}s_{p^j}.
```

Fix $`p\mid b`$ and write $`a=v_p(b)`$. The radial orders give $`h_j=f(p^j)+1/d\in\mathbb Z_{\ge0}`$, with $`h_0=0`$. Integrality follows by induction from the clipped recurrence, because the coefficient of $`h_j`$ is 1 and every nonunit weight decreases the index. Explicitly

```math
\sum_{e\in B}h_{\max(j-ae,0)}=1+s_{p^j}\qquad(j\ge1).
```

For each $`r=1,\ldots,a`$, take the stream $`h_{r+at}`$ at $`t\ge0`$, padded by zero for $`t<0`$. Its translates by $`B`$ give a multiset finite-excess cover of total excess $`\sum_{t\ge0}s_{p^{r+at}}`$. There are finitely many repeated positions because the multiplicity is eventually one. Collapsing them to singletons leaves a Boolean finite-excess cover and decreases the excess by $`d`$ times the number of copies removed. Adding any unused position to a Boolean cover raises the excess by exactly $`d`$, and there are infinitely many such positions by its tail density $`1/d`$. Thus the original multiset excess belongs to $`\mathcal E(B)`$ as well. This also absorbs the extra nonnegative multiple $`d\,v_p(U(1))`$ into one stream total. Condition 1 follows.

## 2. Necessity for primes outside the base

We prove $`s_n\equiv0`$ or $`d-1\pmod d`$ for every $`n>1`$ coprime to $`b`$.

Let $`\zeta`$ be primitive of order $`n`$. Choose $`\beta=b^J`$ such that $`\zeta^\beta=\zeta`$ and $`W(z)=F(z)/F(z^\beta)`$ is rational, using the ratio corollary and iteration. The number $`\lambda=W(\zeta)`$ is finite and nonzero. A nonzero order of $`W`$ at $`\zeta`$ would make $`\log|F(\zeta e^{-t_0\beta^{-k}})|`$ quadratic in $`k`$, by iteration. The two-sided estimate at a root of unity bounds its magnitude by $`O(k)`$. Take $`t_0`$ small so all quantities are nonzero except for the possible limit at the boundary.

The coefficients of $`F`$ have a finite $`\beta`$-kernel, comprising sequences $`(a_{\beta^k m+r})_{m\ge0}`$ from the coefficients $`(a_m)`$ of $`F`$. This follows from the [Adamczewski–Bell–Smertnig theorem](https://doi.org/10.4171/JEMS/1244) on finite-valued Mahler series. Write the kernel series as a vector $`\mathbf F`$ with digit equation $`\mathbf F(z)=A(z)\mathbf F(z^\beta)`$, with $`A(z)`$ an integral polynomial matrix. Every component $`F_i`$ is $`T_i F`$ for $`T_i\in\mathbb Q(z)`$. In fact a digit section $`\Lambda_j`$ obeys $`\Lambda_j(Q(z)F(z^\beta))=(\Lambda_j Q)(z)F(z)`$, and sections of rational series are rational. Apply this to $`F=W F(z^\beta)`$ and then to iterated sections. Their rational vector satisfies

```math
\mathbf T(z)W(z)=A(z)\mathbf T(z^\beta).
```

Put $`h=\min_i\mathrm{ord}_\zeta T_i\le0`$, assigning order $`+\infty`$ to zero. The inequality holds since $`F`$ itself is a kernel series. Comparing terms of order $`h`$ in $`t`$ at $`z=\zeta e^{-t}`$ shows that $`\alpha=\lambda\beta^{-h}`$ is an eigenvalue of $`A(\zeta)`$, so $`\alpha`$ is an algebraic integer.

A kernel series whose multiplier $`T_i`$ has order $`h`$ has at most $`O(X^{1/d})`$ nonzero coefficients up to $`X`$, by the counting bound for $`F`$ and the fixed subsequence defining it. Thus $`|F_i(\zeta e^{-t})|\ll t^{-1/d}`$. Along the iteration $`t=t_0\beta^{-k}`$, the scalar ratio gives $`|F(\zeta e^{-t})|\asymp |\lambda|^k`$, since the ratio after removing $`\lambda`$ converges in product to a nonzero constant. The factor $`T_i`$ has magnitude comparable to $`t^h`$, so $`|\alpha|\le\beta^{1/d}`$. The same proof applies to every conjugate of $`\zeta`$, with the same $`h`$ because all $`T_i`$ have rational coefficients.

The weighted product identity gives

```math
\prod_{e\in B} W(\zeta^{b^e})=\beta^{-s_n}.
```

Indeed this is the limit of the ratio of $`P(z)/(1-z)`$ at $`z`$ and $`z^\beta`$, with $`z^\beta-\zeta\sim\beta(z-\zeta)`$. Each $`\zeta^{b^e}`$ is a Galois conjugate of $`\zeta`$. Taking the norm from $`\mathbb Q(\zeta)`$ gives $`|\mathrm{N}(\lambda)|^d=\beta^{-s_n\varphi(n)}`$. Consequently

```math
1\le|\mathrm{N}(\alpha)|=\beta^{(-h-s_n/d)\varphi(n)}\le\beta^{\varphi(n)/d}.
```

Thus $`0\le-dh-s_n\le1`$, proving the multiplicity congruence. For $`\ell\nmid b`$, apply it to $`n=\ell^j`$. Each $`s_{\ell^j}`$ belongs to $`(d-1)\mathbb N_0+d\mathbb N_0`$. The valuation of $`c`$ adds these with $`d\,v_\ell(U(1))`$, giving condition 2.

## 3. Simultaneous construction

Factor $`b=\prod_{i=1}^t q_i`$ into primes, with repeated factors, and set $`g_i=\prod_{h<i}q_h`$. The digit at each place $`b^j`$ can be written uniquely in mixed radix as $`\sum_i g_i a_{i,j}`$, with $`0\le a_{i,j}<q_i`$. Choose a finite-excess cover $`T_i`$ independently for every slot $`i`$. Define $`A_0`$ by allowing the $`i`$-th slot digit at $`b^j`$ to range over $`0,\ldots,q_i-1`$ when $`j\in T_i`$ and requiring zero elsewhere. All its representations in these digits are unique. Multiplication by $`b^e`$ shifts $`j`$ and preserves the slot.

In the product of the weighted generating series, the first copy of each digit factor combines to $`(1-z)^{-1}`$, since the mixed-radix factors at $`b^j`$ give the full base-$`b`$ factor. Each of the finitely many extra copies in slot $`i`$ multiplies the eventual count by $`q_i`$. The constructed constant is thus $`\prod_i q_i^{E(T_i)}`$, where $`E(T_i)`$ is its excess. This realizes condition 1 independently at all the base primes.

Each $`T_i`$ has $`N/d+O(1)`$ active positions below $`N`$, by its eventual periodic exact covering. The size of $`(A_0-A_0)\bmod b^N`$ is at most $`\prod_i(2q_i-1)^{N/d+O(1)}=o(b^N)`$, using $`2q_i-1<q_i^d`$. For any integer $`m\ge1`$, choose $`m`$ residues greedily modulo a sufficiently large $`b^N`$ whose pairwise differences avoid that set. Disjoint translates of $`A_0`$ by nonnegative representatives of these residues multiply its generating series by a polynomial with value $`m`$ at 1. Thus this operation multiplies the constant by $`m^d`$.

For any $`q\ge1`$, replacing a set $`A_1`$ by $`qA_1+\{0,\ldots,q-1\}`$ multiplies the constant by $`q^{d-1}`$. The generating series becomes $`F_1(z^q)(1+z+\cdots+z^{q-1})`$. The finite factor for the weight 1 cancels the change of denominator from $`1-z`$ to $`1-z^q`$, and the other $`d-1`$ factors each evaluate to $`q`$. Using $`m,q`$ supported on the primes outside $`b`$ realizes every value in condition 2 independently of condition 1. Translate by 1 to obtain a positive set.

## 4. Finite computation and the example $`(1,2,32)`$

Use the finite memory graph of the last $`\max B`$ bits of the indicator of $`T`$. Each step appends a bit and permits only multiplicities $`m_j\ge1`$, with cost $`m_j-1`$. Start from zero memory. Finite excess means entry into the zero-cost subgraph and eventual access to one of its directed cycles. The least total excess in each residue class modulo $`d`$ is a shortest-path problem in the graph augmented by the cost residue, with all vertices on a zero-cost cycle eligible as targets.

Every residue occurs. From a cover of excess $`E`$, shift its positions by $`r\in\{0,\ldots,d-1\}`$, then add all of the first $`r`$ positions. The shift leaves those positions uncovered and decreases the signed excess by $`r`$. The $`r`$ additions increase it by $`dr`$, yielding $`E+(d-1)r`$. Closure under adding $`d`$ shows that $`\mathcal E(B)`$ is exactly the union of the progressions from the least costs of all residues. Finite min-plus residue convolution computes the required sumsets for prime powers dividing $`b`$.

For $`(1,2,32)`$ the exponent set is $`\{0,1,5\}`$. The three tail choices $`3\mathbb N_0`$, $`1+3\mathbb N_0`$, $`2+3\mathbb N_0`$, filled respectively by adding $`\{1\}`$, $`\{0,2\}`$, $`\{0,3\}`$, give excesses $`2,4,3`$. For the lower bound write $`S(x)=\sum_j(m_j-1)x^j`$, a nonnegative integer polynomial. If $`T(x)`$ is the cover indicator series then $`(1+x+x^5)T(x)=1/(1-x)+S(x)`$. At the negative real root $`\rho\in(-1,0)`$ of $`x^3-x^2+1`$, the left side vanishes, since $`1+x+x^5=(x^2+x+1)(x^3-x^2+1)`$ and $`T(x)`$ is analytic in the disk. Thus $`S(\rho)=-1/(1-\rho)=-\rho^2`$. This excludes zero excess. Excess one would give $`S(x)=x^j`$; comparison of absolute values forces $`j=2`$, with the wrong sign. Thus $`\mathcal E(B)=\{2,3,4,\ldots\}`$. For primes outside the base the semigroup is $`\langle2,3\rangle=\{0,2,3,\ldots\}`$. The eventual counts are precisely the multiples of 4 for which no odd prime has valuation one.

> **Lean 4 (partial):** [P3aOnsetFinite](../../formalization/KiwiLean/P3aOnsetFinite.lean) verifies the bounded selector enumeration and the periodic-tail cover witnesses for the three $(1,2,32)$ onset values. The analytic passage from an arbitrary representing set to the selector and the full least-onset conclusions are not formalized.

## 5. Exact onset at any prescribed attainable count

The least onset at a fixed attainable $`c`$ is computable, together with all sets achieving that onset. The construction in Section 3 gives a finite upper bound. Normalize each set to contain zero. If $`P(z)/(1-z)`$ is its representation series, the normalized onset is $`\deg P`$. The shift to a positive set adds $`\min A\sum_i k_i`$, so any optimal positive set has minimum 1. There are finitely many candidate $`P`$ up to the constructed bound. Indeed each early coefficient $`r(n)`$ belongs to $`[0,(n+1)^d]\cap\mathbb Z`$, $`r(0)=1`$, the later coefficients are prescribed by $`c`$, and $`P(z)=(1-z)\sum_n r(n)z^n`$. This imposes $`P(0)=1`$ and $`P(1)=c`$.

[Li–Ma, Section 7 ("Conjectures and Remarks")](https://arxiv.org/pdf/1108.5832#page=31) pointed out the difficulty of deciding whether an Euler product generated by a candidate numerator has only Boolean coefficients. The finite section test below gives such a decision procedure in the positive-weight setting.

For each candidate, factor $`P=P_{\mathrm{nt}}P_c`$ into the nontorsion and cyclotomic factors with constant terms 1. The unique possible nontorsion polynomial $`U`$ must satisfy $`\prod_i U(z^{k_i})=P_{\mathrm{nt}}`$. Calculate its coefficients by the triangular comparison, using the unique weight 1. Its degree must be $`\deg P_{\mathrm{nt}}/\sum_i k_i`$. A noninteger degree or failure of the polynomial product identity rejects the candidate.

The finite Euler exponents of $`P_c/(1-z)`$ give $`E_R`$, and the unique formal $`E=E_R/D`$ is integral since $`D(0)=1`$. Take the primitive common direction $`\mathbf u`$, set $`b_0=\prod_p p^{u_p}`$, and rewrite $`D=D_0(\mathbf x^{\mathbf u})`$ for the corresponding univariate polynomial $`D_0`$. Let $`L`$ be a common multiple of the root orders of all cyclotomic factors of $`D_0`$. By the ray decomposition, any solution requires $`C=(1-\mathbf x^{L\mathbf u})E`$ to be an integer polynomial. Test this by exact polynomial division. With $`C`$ in hand, make the rational ratio $`W_H(z)`$ and the polynomial $`V`$ from the automaticity argument of the all-length proof. Its coprime-torsion cancellation applies already to this candidate because the specialization to primes outside the base sends $`D`$ to $`d`$ and sends $`1-\mathbf x^{L\mathbf u}`$ to zero. Use $`\beta=b_0^L`$, with the same primitive $`b_0`$ as in the exponent substitution. The polynomial $`W_G=W_H V(z^\beta)/V(z)`$ determines the formal series $`G`$ by $`G(z)=W_G(z)G(z^\beta)`$, $`G(0)=1`$. The unique normalized candidate series is $`F=UVG`$, since the Euler and nontorsion identities give its weighted product $`P/(1-z)`$.

To decide if this $`F`$ is Boolean, start at the multiplier $`A=UV`$ and run breadth-first search of $`A\mapsto\Lambda_j(AW_G)`$ for $`0\le j<\beta`$. The degree bound in the all-length proof gives a common bound $`D_1`$ on every multiplier degree. At each reached state check the first $`D_1+1`$ coefficients of $`AG`$. If any is outside $`\{0,1\}`$, reject. The check is finite, and every surviving state is determined by this Boolean prefix, since $`G(0)=1`$. Thus at most $`2^{D_1+1}`$ surviving states can occur. If the search finishes with no rejection, each coefficient of $`F`$ is the constant coefficient of a reached digit section and is Boolean. Also $`F`$ must have infinite support because its weighted product has a pole at 1. This test decides each candidate $`P`$, producing the exact minimum onset and all optimal witnesses by their finite kernels.

For $`(1,2,32)`$, the least positive onsets for counts $`4,8,16`$ are respectively $`101,331,201`$, each with a unique minimizing set. The same finite calculation below proves all three values. Here $`v_2(c)`$ is 2, 3 or 4. The dyadic radical excess is at least 2, so the $`d\,v_2(U(1))`$ term vanishes. A repetition in its cover would lose at least 3 excess on collapsing and is therefore impossible. Thus any witness has a Boolean cover of total excess 2, 3 or 4, and its normalized degree is at least the dyadically weighted excess $`\sum_i 2^i(m_i-1)`$. Digit constructions attain this degree for any such cover.

Here is a finite check of the weighted minima. Let $`\rho\in(-1,0)`$ satisfy $`\rho^3-\rho^2+1=0`$. As in Section 4 the excess polynomial has $`S(\rho)=-\rho^2`$. The vectors of $`\rho^i`$ in the basis $`1,\rho,\rho^2`$, for $`0\le i\le8`$, are

```math
(1,0,0),(0,1,0),(0,0,1),(-1,0,1),(-1,-1,1),(-1,-1,0),(0,-1,-1),(1,0,-2),(2,1,-2).
```

For excess two with budget 66, the only nondecreasing pair with matching vector sum is $`(1,6)`$, realized by $`3\mathbb N_0\cup\{1\}`$. Among nondecreasing triples of indices with $`\sum 2^i\le296`$, the only vector sums $`(0,0,-1)`$ occur at $`(1,4,7)`$ and $`(3,5,8)`$. The first gives a coefficient $`-1`$ at position 5 of the forced cover indicator, by $`t_j=1+[x^j]S-t_{j-1}-t_{j-5}`$ with negative positions zero. The second is realized by $`(2+3\mathbb N_0)\cup\{0,3\}`$. For four indices with $`\sum 2^i\le166`$, the only vector sum $`(0,0,-1)`$ is at $`(1,2,5,7)`$, realized by $`(1+3\mathbb N_0)\cup\{0,2\}`$. The costs are 66, 296 and 166, and translation to a positive set adds 35. At each bound the dyadic cyclotomic factors exhaust the numerator degree. This fixes $`P`$, hence fixes $`F`$ by triangular comparison, proving uniqueness.

The exhaustive list of index multisets in the last paragraph is replayed by `python3 verify_125.py` (see *Reproducibility* below).

## Reviewer's expansion (verification campaign): why the excess multiset determines the degree bound

In Section 5 the dyadic part of $`P`$ is $`\prod_{j\ge1}\Phi_{2^j}(z)^{s_{2^j}}`$ with $`\deg\Phi_{2^j}=2^{j-1}`$. By Section 1 (with $`a=v_2(2)=1`$) the stream $`g_t=h_{1+t}`$ is a multiset cover of $`\mathbb N_0`$ by $`B=\{0,1,5\}`$ with multiplicities $`m_t=1+s_{2^{t+1}}`$. For $`c\in\{4,8,16\}`$ it is Boolean, with excess $`v_2(c)`$: $`v_2(U(1))=0`$, and collapsing a repeated position would lower the excess by a positive multiple of $`3`$ below the minimum $`2`$. Hence $`\deg P\ge\sum_{t\ge0}(m_t-1)2^t`$. Positions $`t\ge9`$ would cost at least $`512`$, so only indices $`0,\ldots,8`$ can carry excess below the stated budgets. This is why the nine vectors $`\rho^0,\ldots,\rho^8`$ suffice.

## Prior work and what is new (verification campaign)

- For $`d=2`$ the criterion allows every $`c\ge1`$. This is a short consequence of Moser's construction and the dilation $`A\mapsto qA+\{0,\ldots,q-1\}`$, so the binary case is not new.
- For $`c=1`$ the criterion reduces to the zero-excess (exact tiling of $`\mathbb N_0`$) case. Here the tuple classification agrees with [Kiss–Sándor 2025, Theorem 1.1](https://doi.org/10.1016/j.jcta.2025.106007), which proves more: it also describes all sets with count exactly $`1`$ at **every** $`n\ge0`$.
- The digit-separation construction of Section 3 is close to [Táfula 2026, Theorem 1.2 and Lemmas 3.1–3.2](https://arxiv.org/abs/2609.11848). Táfula obtains bounded counts from a cyclic tiling of one prime valuation and does not equalize the count. The translate and dilation operations are elementary.
- [Li–Ma 2011, §7](https://arxiv.org/abs/1108.5832) raise the problem of deciding whether an Euler product has Boolean coefficients. Section 5 gives such a decision procedure in the positive-weight setting.
- New as far as we found (queries in the [review report](../../review/reports/p3a.md)): the two necessary valuation conditions, namely the base-prime finite-excess sumsets and the semigroup $`\langle d-1,d\rangle`$ off the base (proved with the norm/eigenvalue argument of Section 2); their simultaneous sufficiency; the onset decision procedure; and the $`(1,2,32)`$ values. For example, $`c=3`$ is not achievable for $`(1,2,4)`$ and $`c=2`$ is not achievable for $`(1,3,9)`$.

## Reproducibility (verification campaign)

- `python3 verify_125.py` (project root): **THEOREM-CRITICAL** for item 3 above (the three onsets of $`(1,2,32)`$). Exact arithmetic in the basis $`1,\rho,\rho^2`$. It enumerates every index multiset with dyadic cost at most the claimed minimum, asserts the exact list of solutions of $`\sum\rho^i=-\rho^2`$, and runs the forced-cover test. Expected output: three lines `2 (1, 6) 66 101`, `3 (3, 5, 8) 296 331`, `4 (1, 2, 5, 7) 166 201`. Runtime under 1 s.
- `python3 checks/p3a_positive_weights_check.py`: SANITY-ONLY and independent. It recomputes the same three minima by exhaustive enumeration of covers, without $`\rho`$. It also builds the three witnesses and checks their exact counts and onsets. Details and hashes are in [`checks/REPLAY-P3a.md`](checks/REPLAY-P3a.md).
- The constant criterion itself (items 1–2) uses no computation.
