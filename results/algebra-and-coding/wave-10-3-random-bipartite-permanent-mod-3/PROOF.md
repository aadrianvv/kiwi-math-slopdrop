> **ID:** `Wave 10.3` · **Category:** Result on Externally Posed Problem
> **Field:** Algebra and coding · **Source Year:** 2017
> **Target / Source:** [Thomassé, Barbados 2017 problem list, #4](https://web.math.princeton.edu/~pds/barbados17/openproblems2017.html)
> **Verification Status:** ✅ Full ranked theorem in Lean 4: [`permanent_mass_uniform`](../../../formalization/KiwiLean/Wave10_3Finish.lean). Build from `formalization/` with `lake build KiwiLean.Wave10_3Finish`. The [existing sanity replays](checks/REPLAY.md) are not used in the Lean proof.
> **Supporting Proofs:** [`supporting/RANDOM-PERMANENT-AUDIT-AND-RATE.md`](supporting/RANDOM-PERMANENT-AUDIT-AND-RATE.md)
> **Scope & Prior-Work Credit:** Credit arXiv:2608.06391 (Sun–Yang–Zeng, Jul/Aug 2026) for field-uniform equidistribution over odd prime powers via the same square-zero algebra, and arXiv:2603.15856 (Hunter–Kwan–Sauermann, Mar 2026, Thm 1.4) for the bounds 1/p ± C/p³ for i.i.d. non-constant entries over F_p. Retained novelty: the exact limit 1/p for independent atom-capped (possibly inhomogeneous) entries over F_p, p odd prime, which answers Barbados 2017 problem 4.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed; the ranked theorem is kernel-checked.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-10-3.md)

---

# The permanent of a random bipartite graph is uniform modulo 3

Candidate for Wave 10. [Thomassé, Barbados 2017, Problem 4](https://web.math.princeton.edu/~pds/barbados17/openproblems2017.html)
asks whether the number of perfect matchings of the uniformly
random bipartite graph with two $`n`$-vertex parts is divisible
by 3 with limiting probability $`1/3`$.
[Sun et al., arXiv:2608.06391](https://arxiv.org/abs/2608.06391)
prove the distinct model of entries **uniform on the whole
finite field**. Their square-zero collision argument is the
starting point below. A targeted search for the 0/1 model,
Thomassé’s problem and nonuniform finite-field permanents
did not locate the following universality argument. This is
a proof draft, not an external priority judgment.

**Theorem.** For any fixed odd prime $`p`$ and fixed
$`\eta<1`$, let $`A_n`$ have arbitrary independent entries
over $`\mathbb F_p`$, all atom probabilities at most $`\eta`$.
Then its permanent converges in law to uniform on $`\mathbb F_p`$,
uniformly over such choices of entry laws.
In the workshop model $`p=3`$ and all entries are independent
uniform bits $`0,1`$, so $`\eta=1/2`$.

## Statement (precise form, added in the 2026-12 verification campaign)

**Source.** Open-problem list of the Barbados Graph Theory Workshop 2017
(Bellairs Institute), item 4, attributed to Stéphan Thomassé: *"Prove that in a
random bipartite graph with n vertices on each side of the bipartition, the number
of perfect matchings is 0 mod 3 with probability 1/3 asymptotically."*

A bipartite graph with labelled parts $`\{r_1,\dots,r_n\}`$ and
$`\{c_1,\dots,c_n\}`$ is the same as its biadjacency matrix
$`A\in\{0,1\}^{n\times n}`$, and its number of perfect matchings is
$`\mathrm{per}A=\sum_{\sigma\in S_n}\prod_i A_{i\sigma(i)}\in\mathbb Z`$.
The uniformly random such graph has independent entries, each $`0`$ or $`1`$ with
probability $`1/2`$. Reducing the entries modulo $`p`$ commutes with the permanent,
so the number of perfect matchings modulo $`p`$ is the permanent of the reduced
matrix over $`\mathbb F_p`$.

**Theorem (precise form).** Fix an odd prime $`p`$ and a real $`\eta\in(0,1)`$.
For each $`n`$ let $`A_n=(\xi_{ij})_{i,j\le n}`$ be a random matrix over
$`\mathbb F_p`$ whose $`n^2`$ entries are independent (not necessarily identically
distributed) and satisfy $`\max_{x\in\mathbb F_p}\Pr(\xi_{ij}=x)\le\eta`$ for all
$`i,j`$. Then

```math
\lim_{n\to\infty}\ \sup\ \max_{x\in\mathbb F_p}\Bigl|\Pr(\mathrm{per}A_n=x)-\frac1p\Bigr|=0,
```

where the supremum is over all choices of entry laws satisfying the atom bound.
For $`p=3`$ and entries uniform on $`\{0,1\}`$ ($`\eta=1/2`$) this gives
$`\Pr(\#\{\text{perfect matchings}\}\equiv0\pmod 3)\to1/3`$, the affirmative answer
to the Barbados question; it also gives limit $`1/3`$ for the residues $`1`$ and $`2`$.

**Scope.** Only the qualitative limit is claimed here; the rate in
[`supporting/RANDOM-PERMANENT-AUDIT-AND-RATE.md`](supporting/RANDOM-PERMANENT-AUDIT-AND-RATE.md)
is a separate sketch. The convergence is not claimed uniformly in $`p`$, and
prime powers $`q`$ with non-uniform entries are not treated (the proof uses that a
nontrivial additive character of $`\mathbb F_p`$ is injective). Odd characteristic
is necessary: over a field of characteristic 2 the permanent is the determinant,
which is not asymptotically uniform. The random $`q`$-regular bipartite model of
Esperet's conjecture (arXiv:2205.14904, Conjecture 4) is a different model and is
not addressed.

**Setup and notation.** $`R_n=\mathbb F_p[x_1,\dots,x_n]/(x_1^2,\dots,x_n^2)`$ has basis
$`x_S=\prod_{j\in S}x_j`$, $`S\subseteq[n]`$; $`R_{n,d}`$ is the span of the $`x_S`$
with $`|S|=d`$, and $`[x_S]F`$ denotes the coefficient of $`x_S`$ in $`F`$. An
*allowed random linear form* is $`L=\sum_j\xi_jx_j`$ with independent coefficients,
each with atom bound $`\eta`$. If $`L_i=\sum_j a_{ij}x_j`$ are the row forms of an
$`m\times n`$ matrix, then $`L_1\cdots L_m=\sum_{|S|=m}\mathrm{per}(A_S)x_S`$,
where $`A_S`$ is the submatrix on the columns $`S`$ (only injective choices of one
variable per factor survive $`x_j^2=0`$); for $`m=n`$ this is
$`\mathrm{per}(A)\,x_{[n]}`$. Write $`e(t)=\exp(2\pi i t/p)`$ for $`t\in\mathbb F_p`$ and

```math
\rho=\rho(p,\eta)=\sup\bigl\{\,|\mathbb E\,e(h\xi)| : h\in\mathbb F_p^{\times},\ \xi \text{ an } \mathbb F_p\text{-valued variable with all atoms}\le\eta\,\bigr\}.
```

The set of laws on $`\mathbb F_p`$ with all atoms $`\le\eta`$ is compact and
$`|\mathbb E e(h\xi)|`$ is continuous, so the supremum is attained; equality
$`|\mathbb E e(h\xi)|=1`$ would force $`e(h\cdot)`$ to be constant on the support of
$`\xi`$, hence (as $`t\mapsto e(ht)`$ is injective for prime $`p`$) a point mass,
contradicting $`\eta<1`$. So $`\rho<1`$. All $`o_n(1)`$ terms below depend only on
$`p,\eta,n`$ (not on the entry laws, nor on $`k`$).

## 1. Square-zero product and the collision estimate

Work in $`R_n=\mathbb F_p[x_1,\ldots,x_n]/(x_1^2,\ldots,x_n^2)`$.
Let $`\gamma_{n,k}`$ be the supremum of the probability a
product of $`n-k`$ independent random linear forms vanishes,
each coefficient independent with atom bound $`\eta`$.
An empty product does not vanish. The top coefficient of
the product of $`n`$ row forms equals the permanent, because
every permutation contributes with positive sign.

If $`G\ne0`$ is homogeneous of degree $`n-k-1`$, let
$`T_G(u)=uG`$ on the space of linear forms and put
$`U=R_{n,1}/\ker T_G`$, $`v_i=x_i+\ker T_G`$.
Set $`s=\dim U`$. As in the uniform-entry proof,
$`s\ge k+1`$: a nonzero coefficient at $`x_S`$ in $`G`$
gives the linearly independent $`x_jG`$, $`j\notin S`$,
by examining $`x_{S\cup\{j\}}`$. Also the $`v_i`$ lie on a
nonzero homogeneous quadratic form $`f`$ on $`U`$ for $`k\ge1`$.
Indeed take distinct $`a,b\notin S`$, and take the coefficient of
$`x_{S\cup\{a,b\}}`$ in $`u^2G`$. This factors through $`U`$
because $`wG=0`$ on the kernel; it vanishes at each $`v_i`$
and is $`2[x_S]G\ne0`$ at $`v_a+v_b`$.

Define $`D(G)=n^{-2}\#\{(i,j):v_i=v_j\}`$.
If $`G=0`$, use $`D(G)=1`$. For any independent allowed
next form $`L=\sum_i \xi_i x_i`$ we claim the uniform estimate

```math
\Pr(LG=0\mid G)
\le aD(G)+(1-a)\mathbf 1_{\{G=0\}}+o_n(1),
\qquad \max(2/p,\eta)<a<1. \qquad (1)
```

The following replaces the uniform-entry rank calculation
with a frequent-vector argument.

If $`G\ne0`$ and $`s>\frac12\log_p n`$, the probability
is at most $`\eta^s=o_n(1)`$. Indeed choose $`s`$ independent
$`v_i`$, condition on all the other coefficients, and use
the at most one possible tuple on those $`s`$ coordinates.
Otherwise there are at most $`p^s\le\sqrt n`$ distinct $`v_i`$.
Call a value frequent if it occurs at least $`K=\lceil (\log n)^2\rceil`$ times, and let $`W`$ be the span of the
frequent values, of dimension $`r`$. All but $`K\sqrt n`$
coordinates are frequent, a fraction $`u_n=1-o(1)`$.

Conditioned on the rare coordinates, the frequent sum
$`\sum_\mathrm{frequent}\xi_i v_i`$ is $`o_n(1)`$-close in total
variation to uniform on $`W`$, uniformly in $`G`$.
To see this, choose a basis of $`W`$ from the frequent values.
The coefficients on at least $`K`$ copies of each basis value
add to a variable $`o(1)`$-close to uniform on $`\mathbb F_p`$.
For a nontrivial additive character, compactness of the
distributions with atom bound $`\eta<1`$ gives a uniform
Fourier modulus $`\rho<1`$: primeness means distinct field
elements have distinct character values. Independence and
Fourier inversion bound this one-coordinate distance by
$`(p-1)\rho^K/2`$. The basis coefficient sums use disjoint
indices, and the remaining shifts cannot increase the error;
the combined error is $`O_p(s\rho^K)=o(1)`$.

There are two cases. If $`f|_W`$ is nonzero, its zero set has
at most $`2p^{r-1}`$ points (Schwartz–Zippel, degree two).
Thus Cauchy–Schwarz on the multiplicities of frequent values gives
$`D(G)\ge u_n^2/(2p^{r-1})`$. The conditional zero probability
is at most $`p^{-r}+o(1)`$, at most
$`(2/p)u_n^{-2}D(G)+o(1)`$.
If $`f|_W=0`$, then $`W\ne U`$. At least one rare coordinate
has nonzero image in $`U/W`$; conditioning on the other rare
coordinates bounds the chance their quotient sum vanishes by
$`\eta`$. Given those coordinates, every feasible shift inside
$`W`$ is canceled by the frequent sum with probability at most
$`p^{-r}+o(1)`$. Now Cauchy–Schwarz gives
$`D(G)\ge u_n^2/p^r`$ using all $`p^r`$ possible frequent
values. The bound is $`\eta u_n^{-2}D(G)+o(1)`$.
Since $`a`$ is bigger than both constants, (1) follows.

*Details added in the verification campaign.* (i) If $`G=0`$ then
$`LG=0`$ surely and (1) reads $`1\le a+(1-a)`$. (ii) The Cauchy–Schwarz step: if
$`c_w`$ is the number of frequent coordinates $`i`$ with $`v_i=w`$ and $`m`$ is the
number of distinct frequent values, then
$`n^2D(G)\ge\sum_w c_w^2\ge(\sum_w c_w)^2/m=(u_nn)^2/m`$, with
$`m\le|W\cap\{f=0\}|\le2p^{r-1}`$ in the first case (all $`v_i`$ lie on $`f=0`$;
$`f|_W`$ is a nonzero polynomial function of degree $`2`$ on $`W\cong\mathbb F_p^r`$,
so $`r\ge1`$ and Schwartz–Zippel applies) and $`m\le|W|=p^r`$ in the second.
(iii) In the second case the conditional bound is
$`\mathbb E[\mathbf 1\{\text{rare sum}\in W\}\Pr(\text{frequent sum}=-\text{rare sum}\mid\text{rare})]\le\eta(p^{-r}+o(1))`$.
(iv) Since $`D(G)\le1`$ and $`u_n\to1`$, $`cu_n^{-2}D(G)\le cD(G)+(u_n^{-2}-1)`$ for
$`c\in\{2/p,\eta\}`$, and $`c\le a`$; the additive losses
$`u_n^{-2}-1=O((\log n)^2/\sqrt n)`$, $`\eta^{s}\le n^{-\log_p(1/\eta)/2}`$ and the
Fourier error $`O(\log n\cdot\rho^{(\log n)^2})`$ depend only on $`p,\eta,n`$.

For $`i\ne j`$, $`v_i=v_j`$ is equivalent to the image of
$`G`$ vanishing after imposing $`x_j=-x_i`$. Indeed
$`\mathrm{Ann}(x_i-x_j)=(x_i+x_j)R_n`$:
write an element as $`A+x_iB+x_jC+x_ix_jD`$ with all
four coefficients involving neither variable, and check
that multiplication by $`x_i-x_j`$ kills it exactly when
$`A=0,B=C`$. The quotient is a square-zero ring on $`n-1`$
variables. The projected forms have their $`i,j`$ coefficients
replaced by the difference, still with atom bound $`\eta`$,
and all other coefficients remain independent of it and of
each other. This gives

```math
\mathbb E D(G)\le\frac1n+\frac{n-1}{n}\gamma_{n-1,k}
```

when $`G`$ is the product of $`n-k-1`$ allowed forms.

*Details added in the verification campaign.* Counting the $`n`$ diagonal pairs
separately, $`\mathbb E D(G)=\frac1n+\frac1{n^2}\sum_{i\ne j}\Pr(v_i=v_j)`$ (this also
holds on $`\{G=0\}`$, where every $`v_i=0`$). The new coefficient of $`x_i`$ is
$`\xi_i-\xi_j`$, and $`\Pr(\xi_i-\xi_j=c)=\sum_t\Pr(\xi_i=c+t)\Pr(\xi_j=t)\le\eta`$. The
image of $`G`$ is a product of $`(n-1)-k`$ independent allowed forms in the
$`n-1`$ variables of the quotient, so $`\Pr(v_i=v_j)\le\gamma_{n-1,k}`$, which gives
the display.

## 2. Near-square nonvanishing

Apply (1) with $`G`$ that product:

```math
\gamma_{n,k}\le a/n+a(n-1)\gamma_{n-1,k}/n+
(1-a)\gamma_{n,k+1}+o_n(1). \qquad (2)
```

The error is uniform and the formula holds for $`k\ge1`$ with
$`n-k\ge1`$. Independently, the first failure to be nonzero
when making a product of $`n-k`$ forms occurs with probability
at most $`\sum_{j\ge k+1}\eta^j=\eta^{k+1}/(1-\eta)`$.
This uses the rank lower bound from a nonzero monomial at
each intermediate stage, conditioning on the past, then
the independent-coordinate pivot bound used above.
Write $`L_k=\limsup_{n\to\infty}\gamma_{n,k}`$. By (2),
$`L_k\le aL_k+(1-a)L_{k+1}`$, hence $`L_k\le L_{k+1}`$.
The geometric bound forces $`L_k=0`$ for every fixed $`k\ge1`$.

## 3. Equidistribution of the square permanent

Now take $`G`$ to be the product of the first $`n-2`$ rows.
The same coordinate collision estimate at $`k=1`$ gives
$`\mathbb E D(G)=o(1)`$. Because $`D(G)\ge p^{-s}`$ when
the quotient has rank $`s`$, this proves $`s\to\infty`$
in probability uniformly (and includes the $`G=0`$ case
with $`s=0,D=1`$). The matrix of the symmetric bilinear
form $`[x_1\cdots x_n]uvG`$ on linear forms has rank
exactly $`s`$: the top-coefficient pairing of degrees
1 and $`n-1`$ is nondegenerate, with $`x_i`$ paired to
$`x_{[n]\setminus\{i\}}`$.

Let $`Y`$ be row $`n-1`$, and let $`w=BY`$ for this
bilinear-form matrix $`B`$. Choose $`s`$ independent
rows of $`B`$. Every exact value of $`w`$ on those selected
coordinates has conditional probability at most $`\eta^s`$:
use an invertible $`s`$-column minor and condition on
all other entries of $`Y`$. Choose a fixed $`\delta\in(0,1/2]`$
so small that $`H(\delta)+\delta\log(p-1)<-\log\eta`$,
where $`H`$ is the binary entropy function in natural units.
The number of possible vectors on the selected coordinates
with at most $`\delta s`$ nonzero entries is at most
$`(s+1)\exp(s[H(\delta)+\delta\log(p-1)])`$.
Thus the number of nonzero entries in $`w`$ tends to
infinity in probability, uniformly over the entry laws.

The permanent is the dot product of $`w`$ with the final
independent row. Conditional on $`w`$, each nontrivial
Fourier coefficient of this dot product is bounded in
modulus by $`\rho^{\#\{i:w_i\ne0\}}`$, with the same
uniform $`\rho<1`$ from the frequent-vector argument.
Its expectation tends to zero, and Fourier inversion proves
the theorem.

*Assembly of Section 3, added in the verification campaign.* Let $`N`$ be the
number of nonzero entries of $`w`$. Here $`w`$ depends only on rows $`1,\dots,n-1`$,
and the last row is independent of them, so for $`h\ne0`$
$`|\mathbb E\,e(h\mathrm{per}A_n)|\le\mathbb E\rho^{N}`$ (for $`w_j\ne0`$,
$`t\mapsto e(hw_jt)`$ is a nontrivial character). Fix $`M`$. On $`\{s\ge s_0\}`$ with
$`\delta s_0>M`$, the binomial-entropy count (valid because $`\delta\le1/2`$, so
$`\binom sj\le e^{sH(\delta)}`$ for $`j\le\delta s`$) gives
$`\Pr(N\le M\mid G)\le\varepsilon(s_0):=\sup_{s\ge s_0}(s+1)\exp\bigl(s[H(\delta)+\delta\log(p-1)+\log\eta]\bigr)`$,
which tends to $`0`$ as $`s_0\to\infty`$. Also
$`\Pr(s<s_0)\le\Pr(D(G)\ge p^{-s_0})\le p^{s_0}\,\mathbb E D(G)\le p^{s_0}(1/n+\gamma_{n-1,1})`$.
Hence $`\mathbb E\rho^N\le\rho^M+\varepsilon(s_0)+p^{s_0}(1/n+\gamma_{n-1,1})`$; letting
$`n\to\infty`$ (Section 2), then $`s_0\to\infty`$, then $`M\to\infty`$ shows
$`\sup\mathbb E\rho^N\to0`$. Finally
$`\Pr(\mathrm{per}A_n=x)-\frac1p=\frac1p\sum_{h\ne0}e(-hx)\mathbb E\,e(h\mathrm{per}A_n)`$
is at most $`\frac{p-1}p\sup\mathbb E\rho^N`$ in absolute value.

## Prior work and what is new

*(Section added in the 2026-12 verification campaign; the two 2026 papers were opened and read.)*

- **Square-zero encoding, collision identity and recurrence.** The algebra
  $`R_n`$, the identity $`L_1\cdots L_m=\sum_{|S|=m}\mathrm{per}(A_S)x_S`$, the
  quotient $`U`$ with $`\dim U\ge k+1`$, the nonzero quadratic form through the
  $`v_i`$, the identity $`\mathrm{Ann}(x_i-x_j)=(x_i+x_j)R_n`$ with
  $`R_n/(x_i+x_j)\cong R_{n-1}`$, and the resulting recurrence in $`(n,k)`$ are due to
  S. Sun, Y. Yang, J. Zeng, *Asymptotic uniformity of permanents of random matrices
  over finite fields of odd characteristic*, [arXiv:2608.06391](https://arxiv.org/abs/2608.06391)
  (v1 28 Jul 2026, v2 14 Aug 2026): Lemma 2.1, Lemma 2.4 (zero count of a quadratic
  form), Lemma 3.1, Lemma 3.2, Proposition 4.1 and Theorem 1.2. They prove the
  theorem for entries **uniform on $`\mathbb F_q`$**, every odd prime power $`q`$, with
  total-variation error $`O(\log n/n)`$ uniform in $`q`$. In the uniform model
  $`\Pr(LG=0\mid G)=p^{-s}`$ exactly; estimate (1) is what replaces this here.
- **General entry distributions.** Z. Hunter, M. Kwan, L. Sauermann, *Permanents of
  random matrices over finite fields*, [arXiv:2603.15856](https://arxiv.org/abs/2603.15856)
  (Mar 2026), Theorem 1.4: for i.i.d. entries with any non-constant law $`\mu`$ on
  $`\mathbb F_p`$, $`p\ge3`$, every residue $`z`$ has
  $`1/p-C/p^3\le\liminf_n\Pr(\mathrm{per}A=z)\le\limsup_n\Pr(\mathrm{per}A=z)\le1/p+C/p^3`$.
  This covers the Barbados model with bounds, but not the limit $`1/3`$. Their
  Lemma 3.7 (a sum of many independent $`\mu`$-variables with nonzero coefficients is
  almost uniform) is the mechanism used in the frequent-vector step and in the
  last-row Fourier step here, and their Corollary 2.4 is the uniform-entry version
  of the geometric bound in Section 2. Their Conjecture 1.2 and the conjecture of
  Ghasemi–Gross–Kopparty (APPROX/RANDOM 2025, LIPIcs 353, paper 37;
  [arXiv:2512.03221](https://arxiv.org/abs/2512.03221); also ECCC TR25-206) concern
  the uniform model.
- **Related questions.** Kopparty, Oberwolfach Report 1/2017, Problem 9 (uniform
  entries over $`\mathbb F_3`$; cited by both papers above, not opened here);
  L. Esperet, *Antifactors in bipartite multigraphs*,
  [arXiv:2205.14904](https://arxiv.org/abs/2205.14904) (v2 2026), Conjecture 4
  (random $`q`$-regular bipartite graphs: a different model, not addressed);
  Lyapkov–Sevast'yanov (1996; $`n\times m`$ matrices with $`m`$ fixed) and Vinh
  (SIAM J. Discrete Math. 26 (2012) 997–1007; growing fields, restricted entries)
  treat other regimes.
- **What this writeup adds.** The exact limit $`1/p`$ for **independent, possibly
  non-identically distributed entries with all atoms at most a fixed $`\eta<1`$**
  over a fixed odd prime field, uniformly over such laws. This upgrades
  Hunter–Kwan–Sauermann Theorem 1.4 from bounds to the limit (and to inhomogeneous
  entries), extends Sun–Yang–Zeng from uniform to atom-capped entries over prime
  fields, and answers Thomassé's Barbados 2017 problem 4. The new ingredients are
  estimate (1) (frequent-value averaging plus a Schwartz–Zippel/Cauchy–Schwarz
  collision count), the geometric bound for atom-capped entries, and the
  entropy argument in Section 3. Searches (queries listed in the review report)
  found no earlier proof of the Bernoulli case; this is a negative search, not a
  priority certificate.

## Reproducibility

The proof uses no computation. Both bundled scripts are **SANITY-ONLY**:
[`checks/replay_random_permanent_lemmas.py`](checks/replay_random_permanent_lemmas.py)
exhaustively checks the finite algebraic identities of Sections 1 and 3 for
$`n\le4`$, $`p\in\{3,5\}`$, and
[`checks/sanity_permanent_distribution.py`](checks/sanity_permanent_distribution.py)
(added 2026-12; independent of the proof) gives the exact law of
$`\mathrm{per}\bmod 3`$ for 0/1 matrices with $`n\le4`$ and seeded Monte Carlo
estimates up to $`n=14`$ (Barbados model at $`n=14`$: frequencies
$`0.329, 0.336, 0.335`$). Exact commands, expected output and runtimes are in
[`checks/REPLAY.md`](checks/REPLAY.md).

## Lean ranked closure

[`wave10_3_ranked_closure`](../../../formalization/KiwiLean/Wave10_3Closure.lean)
proves the actual `Matrix.permanent` law is asymptotically uniform over every
residue modulo each fixed odd prime, uniformly over all independent entry laws
with a common atom cap. It also proves the literal uniform-`0/1` modulo-three
workshop model as a direct instance, including its probability-mass axioms.

From `formalization/`, run `./replays/check-wave10-3-cold.sh`. The strict
22-module cold replay passed with source hashes, warnings as errors,
`--error=hasSorry`, and 98 axiom reports using only `propext`, `Classical.choice`,
and `Quot.sound`. External scripts remain sanity-only. See
[the verification record](../../../formalization/WAVE10-3-SCOPE.md).
