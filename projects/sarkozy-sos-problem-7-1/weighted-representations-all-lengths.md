# Positive weights in Sárközy–Sós Problem 7.1 at every length

Signed-off proof. The only analytic route presented below is the one checked in the [proof audit](AUDIT.md).

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/p3a.md)

> **Lean 4 (🟡):** The [general constructive direction](../../formalization/KiwiLean/P3aConstructive.lean) produces an infinite positive set for every indexed list of powers whose exponents contain zero and tile a finite cyclic group. The [prescribed-constant construction](../../formalization/KiwiLean/P3aConstants.lean) realizes the valuation conditions simultaneously. The analytic necessity direction and the least-onset classification remain open in Lean.

## Setup and notation (added in the verification campaign)

*Source question.* [Sárközy–Sós, "On additive representation functions" (1997), §7, Problem 7.1, p. 145](https://users.renyi.hu/~sos/1997_On_additive_representation_functions.pdf#page=17): for which $`(c_1,\ldots,c_k)`$, $`c_i\in\mathbb Z`$, can the function counting the solutions of $`c_1a_1+\cdots+c_ka_k=n`$ with $`a_1,\ldots,a_k\in A`$ be constant for $`n>N_0`$? This file answers the question for **positive** coefficient lists, as it is posed in [Rué–Spiegel (2020), §1](https://arxiv.org/abs/1802.07597).

*Conventions.* A coefficient list $`(k_1,\ldots,k_d)`$ is indexed: repeated weights are allowed and occupy different slots. For an infinite $`A\subseteq\mathbb Z_{>0}`$,

```math
R_A(n)=\#\{(a_1,\ldots,a_d)\in A^d:\ k_1a_1+\cdots+k_da_d=n\},
```

so tuples are **ordered** and entries may repeat. "Eventually a positive constant" means: there are $`c\ge1`$ and $`n_0`$ with $`R_A(n)=c`$ for every $`n\ge n_0`$. Because all weights are positive, replacing $`A`$ by $`A+t`$ replaces $`R_A(n)`$ by $`R_A(n-t\sum_ik_i)`$, so it makes no difference whether $`A\subseteq\mathbb Z_{>0}`$ or $`A\subseteq\mathbb Z_{\ge0}`$; the proof normalizes $`0\in A`$. A finite set $`B\subseteq\mathbb Z_{\ge0}`$ *tiles* $`\mathbb Z/N`$ if there is $`C\subseteq\mathbb Z/N`$ such that every residue is $`\beta+\gamma`$ for exactly one pair $`(\beta,\gamma)\in B\times C`$.

*Restated theorem.* For $`d\ge2`$: an infinite $`A\subseteq\mathbb Z_{>0}`$ with $`R_A`$ eventually equal to a positive constant exists **iff** there are an integer $`b\ge2`$ and a set $`B\subseteq\mathbb Z_{\ge0}`$ of $`d`$ distinct exponents with $`\{k_1,\ldots,k_d\}=\{b^\beta:\beta\in B\}`$ (so the weights are pairwise distinct and $`1`$ is one of them) such that $`B`$ tiles $`\mathbb Z/N`$ for some $`N\ge1`$. The admissible eventual constants for such a list are determined in the [constants supplement](weighted-representations-constants.md). Examples: $`(1,2,32)`$ is admissible ($`\{0,1,5\}`$ tiles $`\mathbb Z/3`$), while $`(1,1,2)`$, $`(1,2,3)`$, $`(1,2,6)`$ and $`(1,2,8)`$ are not.

Symbols used below: $`F(z)=\sum_{a\in A-\min A}z^a`$; $`P`$ the numerator of the representation series; $`U`$ the nontorsion part, $`H=F/U`$; $`e(n)`$, $`e_R(n)`$ Euler exponents; $`S`$ the finite set of relevant primes, $`m=|S|`$; $`\mathbf x=(x_p)_{p\in S}`$; $`D(\mathbf x)=\sum_i\mathbf x^{v(k_i)}`$, $`d=D(\mathbf 1)`$; $`E,E_R`$ the valuation generating series; $`s_n`$ the order of $`P`$ (equivalently of $`R`$) at a primitive $`n`$-th root of unity, $`n>1`$, and $`s_1=-1`$; $`f(n)`$ the radial orders of Section 1. Further expansions of the most compressed steps are collected in the section *Reviewer's expansions* at the end.

The full positive-weight existence classification below is [kernel-checked in Lean](../../formalization/p3a-existence/README.md), including the singleton case. This does not mark the separate constants/onset supplement or automaticity corollary as fully formalized.

## Theorem

Let $`d\ge2`$ and let $`k_1,\ldots,k_d`$ be positive integers, with repetitions allowed. There exists an infinite set $`A\subseteq\mathbb Z_{>0}`$ such that the finite number of ordered representations $`n=\sum_i k_i a_i`$, $`a_i\in A`$, is eventually a positive constant if and only if the weights are distinct powers of one integer $`b\ge2`$ and their exponent set tiles a finite cyclic group by translation. The exponent set contains zero. Here a tile means that its sums with some complement give every residue exactly once. For $`d=1`$ the admissible weight is 1.

The proof has four steps.

1. Eventual constancy gives a rational weighted product for the series $`F`$ of the set. Removing nontorsion zeros turns this into an integral Euler quotient $`E=E_R/D`$ in the prime valuations. Root-of-unity averages show that its coefficients are bounded, and multivariate Kronecker gives cyclotomic monomial denominators.
2. The logarithm of the zero-free series is uniformly $`O(\log(1/(1-r)))`$ on circles of radius $`r`$. Parseval constrains the support of $`E`$. The $`S`$-unit moment argument in Section 3 proves that the support is a finite collection of periodic lattice rays and points.
3. Root-of-unity averages also give a lower bound $`-1/d`$ on every rational orthant tail of $`E`$. If its denominator factors of value greater than one used multiple directions, a negative periodic phase in one direction and averaging over the other phases would violate that bound. The surviving direction contains all the weight valuation vectors.
4. With the weights on one ray, the same radial recurrence becomes a finite-excess digit covering. Its eventual periodic part is a cyclic tiling. The digit construction gives the converse.

This answers the positive-weight existence question in [Sárközy–Sós Problem 7.1 (1997)](https://users.renyi.hu/~sos/1997_On_additive_representation_functions.pdf), as formulated by Rué and Spiegel. The original survey allows signed integer coefficients. [Cilleruelo–Rué (2009)](https://doi.org/10.1112/blms/bdn123) settled two positive weights, [Rué–Spiegel (2020), Theorem 1.1](https://arxiv.org/abs/1802.07597) excluded families in larger lengths, and [Kiss–Sándor (J. Combin. Theory Ser. A 213 (2025) 106007), Theorem 1.1](https://doi.org/10.1016/j.jcta.2025.106007) ([arXiv:2303.09878](https://arxiv.org/abs/2303.09878)) classified exact uniqueness at every nonnegative integer. The latter already implies a counterexample, for instance $`(1,2,16,32)`$, to Rué–Spiegel's Conjecture 5.1 (eventual constancy only for $`(1,k,\ldots,k^{d-1})`$). The present theorem treats arbitrary positive eventual constants and arbitrary lengths for positive weights.

For comparison, [Hegarty, Theorem 2.1(ii) and Remark 2.2](https://arxiv.org/abs/0712.4399) give positive sets with uniqueness among equivalence classes for primitive mixed-sign forms. When the coefficient subset sums are all distinct, this also gives ordered uniqueness. In particular every coprime opposite-sign pair admits ordered count one at positive integers, using the same theorem and observing that for the pair $`(1,-1)`$ each equivalence class at a nonzero value is a single ordered pair. The general ordered mixed-sign problem has additional constraints. For instance $`(1,1,-1)`$ gives infinitely many representations at every member of any infinite $`A`$. The sources checked for this draft did not supply a complete mixed-sign criterion for finite ordered counts.

[Rué (2013), Theorem 1](https://doi.org/10.1016/j.ejc.2013.05.017) excludes eventual constants when the multiplicities of the distinct weights have a common divisor greater than 1. [Li–Ma (2011)](https://arxiv.org/abs/1108.5832) exclude families with a prime valuation separating the smallest distinct weight. Their Section 4 also develops a cyclotomic reduction and recurrences for Euler exponents. [Táfula (2026), Theorem 1.2 and Lemma 3.1](https://arxiv.org/abs/2609.11848) use cyclic tilings by prime valuations to put base-$`p`$ digit supports in disjoint residue classes and obtain eventually positive, bounded counts. This overlaps the digit-partition idea in the sufficiency proof below. The present results give necessity for eventual equality and classify the possible values of the eventual constant.

## 1. Rational Euler quotient and radial orders

Translate by $`\min A`$ and write $`F(z)=\sum_{a\in A-\min A}z^a`$. Then $`F(0)=1`$ and

```math
\prod_i F(z^{k_i})=R(z)=\frac{P(z)}{1-z},\qquad P\in\mathbb Z[z],\quad P(0)=1,\quad P(1)>0.
```

The eventual constant is positive since arbitrarily large integers have representations. The weights have gcd 1 because all represented integers are divisible by their gcd. Real monotonicity, using $`K=\max k_i`$, gives $`R(e^{-t})\le F(e^{-t})^d\le R(e^{-t/K})`$. Thus $`F(r)\asymp(1-r)^{-1/d}`$.

First separate all nontorsion roots of $`P`$. Let $`k_0=\min k_i`$ occur $`m_0`$ times. For $`\alpha\ne0`$ that is not a root of unity, choose $`\beta^{k_0}=\alpha`$ and recursively set

```math
m(\alpha)=\bigl(\mathrm{ord}_{\beta}P-\sum_{k_i>k_0}m(\beta^{k_i})\bigr)/m_0.
```

The sampled arguments of $`P`$ are rational powers of $`\alpha`$, allowing root-of-unity factors, with exponents $`\prod (k_i/k_0)/k_0`$. Beyond a finite depth no sampled point is a root of $`P`$. Indeed the exponents grow uniformly with depth, and a fixed root can occur at only one exponent, because $`\alpha`$ is nontorsion. This also covers the immediate termination when all weights equal $`k_0`$. If a branch hits a root, $`\alpha^{-1}`$ is an algebraic integer, since some power equals a power of an integral reciprocal root of $`P`$. By Kronecker some conjugate of $`\alpha`$ lies inside the unit disk. Transport any choice tree to that conjugate. There the recurrence calculates actual orders of $`F`$, since the moduli strictly shrink along recursive branches and $`F(0)=1`$. This proves choice independence, Galois invariance and nonnegative integrality. The recurrence implies that any $`m(\alpha)>0`$ puts every $`k_0`$-th root of $`\alpha`$ among the finitely many roots of $`P`$. Thus

```math
U(z)=\prod_{\alpha}(1-z/\alpha)^{m(\alpha)}\in\mathbb Z[z].
```

The order recurrence shows that $`\prod_i U(z^{k_i})`$ has exactly the nontorsion divisor of $`R`$.

Write $`H=F/U`$ and $`R_c=R/\prod_i U(z^{k_i})`$. The function $`H`$ is holomorphic and zero-free in the disk, with $`H(0)=1`$ and integral formal coefficients. The rational function $`R_c`$ is cyclotomic, has constant term 1 and has a pole of order one at 1. Write $`e(n)`$, $`e_R(n)`$ for the integral Euler exponents in the expansions by factors $`1-z^n`$ of $`H`$, $`R_c`$, respectively. Formal elimination of coefficients gives uniqueness and integrality. Cyclotomic factorization gives finite support for $`e_R`$. Let $`S`$ be the finite set of primes in the weights and the indices of that support. For a positive integer $`k`$ supported on $`S`$ let $`v(k)=(v_p(k))_{p\in S}`$. The generating polynomials or series on valuation indices satisfy

```math
D(\mathbf x)=\sum_i\mathbf x^{v(k_i)},\qquad
D E=E_R,\qquad
E(\mathbf x)=\sum_{\mathbf v\ge0}e\Bigl(\prod_{p\in S}p^{v_p}\Bigr)\mathbf x^{\mathbf v},\qquad
E_R(\mathbf1)=-1.
```

Euler coefficients outside $`S`$ vanish. Each fixed vector of valuations outside $`S`$ gives a separate equation in the formal power series domain with multiplier $`D`$ and zero right-hand side. Write $`m=|S|`$.

For $`n\ge1`$ average $`\log|F(\zeta e^{-e^{-x}})|`$ over primitive $`n`$-th roots $`\zeta`$. The absolute value of this average is $`O_n(x)`$ with uniformly bounded leading constants. The upper bound $`x/d+O(1)`$ follows from positive coefficients. For the lower bound evaluate the product at a $`k_i`$-th root of $`\zeta e^{-e^{-x}}`$ and use the upper bound for the other factors and the finite maximum root order of $`P`$. At every fixed $`n`$ the product identity relates the averages at orders $`n/\gcd(n,k_i)`$, with arguments shifted by $`-\log k_i`$, to $`-s_n x+O(1)`$, where $`s_n`$ is the order of $`R`$ at primitive $`n`$-th roots. Powering maps cover these smaller primitive-root sets with equal-size fibers. Integrate in $`x`$ up to $`X`$ and divide by $`-X^2/2`$. The bounded shifts change the integrals by $`O_n(X)`$. A diagonal subsequence defines bounded limits $`f(n)\ge-1/d`$, with $`f(1)=-1/d`$. They satisfy

```math
\sum_i f(n/\gcd(n,k_i))=s_n.
```

For a prime subset $`I\subseteq S`$, write $`f_I(\mathbf j)=f(\prod_{p\in I}p^{j_p})`$. A subscript $`I`$ on a rational function or polynomial sets all variables outside $`I`$ to 1. On the nonnegative $`I`$-orthant let $`T_p`$ be the backward shift clipped at zero. Then $`D_I(\mathbf T) f_I=s_I`$, where $`s_I(\mathbf j)`$ is the finite Euler tail of $`E_{R,I}`$ on exponents at least $`\mathbf j`$. Apply $`\Delta_I=\prod_{p\in I}(1-T_p)`$. The resulting array vanishes on coordinate faces, so multiplication by $`D_I`$ implements its clipped shifts on ordinary generating series. If $`G_I`$ generates $`\Delta_I f_I`$, it follows that

```math
D_I G_I=(-1)^{|I|}\Bigl(\prod_{p\in I}x_p\Bigr)E_{R,I}.
```

In particular $`G_S=(-1)^m(\prod_{p\in S}x_p)E`$. This proves boundedness of the integral coefficients of $`E`$ and holomorphy in the open unit polydisk.

## 2. Denominator factors and an analytic bound

The content of $`D`$ is 1 since it would divide $`E_R(\mathbf1)=-1`$. Let $`V`$ be a primitive irreducible factor in the reduced denominator of $`E`$. Its constant term is $`\pm1`$. Otherwise choose a prime $`\ell`$ dividing $`V(0)`$, and let $`j`$ be its multiplicity in $`D`$. The integral formal identity shows $`V^j\mid E_R`$ in $`\mathbb Z_\ell[[\mathbf x]]`$. This is the faithfully flat completion of $`\mathbb Z[\mathbf x]_{(\ell,\mathbf x)}`$, so the containment contracts. As $`V`$ is prime and is in the maximal ideal, its divisibility contracts also to $`\mathbb Z[\mathbf x]`$, contradicting survival in the reduced denominator. See [Stacks Tag 00MC](https://stacks.math.columbia.edu/tag/00MC).

The reduced denominator factors are zero-free in the open polydisk. A zero there forces the numerator to vanish to the corresponding order on a complex component, by holomorphy and the smooth points of that component. Zariski density and conjugacy of the components of a rational irreducible polynomial then give cancellation. Jensen applied to $`t\mapsto V(t e^{i\theta_1},\ldots,t e^{i\theta_m})`$ gives mean log modulus zero on $`|t|=1`$ since all roots have modulus at least one and the constant is $`\pm1`$. The positive log part is uniformly bounded, hence the negative part has uniformly bounded integral also. Fubini over the phases gives logarithmic Mahler measure zero. The [multivariate Kronecker theorem](https://www.maths.ed.ac.uk/~chris/papers/Smyth_MMeasure_submit010816.pdf), in Boyd's formulation quoted as Proposition 5 by Smyth, gives, up to sign, $`V=\Phi_h(\mathbf x^{\mathbf u})`$, where $`\mathbf u`$ is a primitive integer direction. As $`V(0)\ne0`$, orient $`\mathbf u\ge0`$. Indeed a primitive Laurent direction with mixed signs would have neither endpoint at exponent zero in the polynomial factor. Also $`h>1`$, since $`D(\mathbf1)=d>0`$. All factors of $`D`$ with absolute value greater than 1 at $`\mathbf1`$ survive in full multiplicity, since $`E_R(\mathbf1)=-1`$.

$`|\log|H(z)||\ll\log(1/(1-|z|))`$ uniformly near the circle. An upper bound follows from $`|F(z)|\le F(|z|)`$ and the uniform lower bound $`|U(z)|\gg(1-|z|)^{\deg U}`$ near the circle. For the lower bound evaluate the weighted product for $`H`$ at a $`k_i`$-th root of $`z`$, use the uniform polynomial lower bound for $`|R_c|`$ and the upper bounds for the other factors. If $`\log H(z)=\sum_{n\ge1}b(n)z^n`$ denotes the branch zero at zero, then

```math
b(n)=-\sum_{a\mid n}\frac{a}{n}e(a),\qquad
e(n)=-\sum_{a\mid n}\frac{\mu(a)}{a}b(n/a).
```

Parseval for the real part of $`\log H`$ at radius $`e^{-1/X}`$ gives $`\sum_{n\le X}|b(n)|^2=O(\log^2 X)`$. Restrict to $`S`$-smooth indices in the inversion. Only finitely many squarefree divisors supported on $`S`$ occur as possible $`a`$, so $`\sum_{n\le X}|e(n)|^2=O(\log^2 X)`$. Integrality gives the support bound

```math
\#\{\mathbf v\ge0:\|\mathbf v\|_1\le T,\ [\mathbf x^{\mathbf v}]E\ne0\}=O((T+1)^2).
```

## 3. From quadratic support to rays

Since the reduced cyclotomic factors divide binomials $`1-\mathbf x^{h\mathbf u}`$, write $`E`$ with a denominator made of finitely many binomials $`1-\mathbf x^{\mathbf w}`$, $`\mathbf w\ge0`$ nonzero. Its coefficients are polynomial functions on finitely many rational polyhedral lattice cells and residue classes. For an elementary proof, start with the polynomial numerator. Induct on multiplication by $`1/(1-\mathbf x^{\mathbf w})`$. The contribution from each previous cell and residue class is a sum of a polynomial in $`\mathbf v-n\mathbf w`$ over $`n\ge0`$. Cell inequalities bound $`n`$ by maxima and minima of rational affine functions of $`\mathbf v`$, with a finite upper bound from the orthant. Partition by the active endpoint functions. Residue constraints either exclude $`n`$ or give one arithmetic progression, after splitting the residue classes for $`\mathbf v`$. Refine the modulus to make the rounded endpoints affine on each residue class, and split off empty intervals. Polynomial summation gives the next polynomial pieces. A finite common refinement combines all contributions. Use disjoint cells on lattice points, and turn strict rational bounds into weak ones by clearing and rounding integer inequalities.

For each such cell $`P`$, let $`W`$ be the span of its recession cone. The projection of $`P`$ modulo $`W`$ is bounded by the polytope-plus-cone description of a pointed polyhedron. As $`W`$ is rational, the projected lattice is discrete, giving finitely many affine slices parallel to $`W`$. In a slice and residue class containing a point $`\mathbf v_0`$, choose $`\dim W`$ independent recession lattice vectors that preserve the residue. The coefficient polynomial is bounded on the grid obtained by adding their nonnegative integer combinations to $`\mathbf v_0`$. A polynomial bounded on that grid is constant on the affine slice. If the constant is nonzero and $`\dim W>2`$, the grid violates the quadratic support bound. Hence the support is a finite disjoint partition into constant-valued lattice pieces on affine lines, affine planes, and points. The partition uses one common modulus $`L`$ for the residue classes.

Keep the notation $`b(n)`$ for the coefficients of $`\log H`$. If $`n=am`$ with $`a`$ $`S`$-smooth and $`(m,\prod_{p\in S}p)=1`$, the divisor formula gives $`b(am)=b(a)/m`$. Also $`b(a)=O(1)`$ since $`e`$ is bounded and $`\sum_{q\text{ }S\text{-smooth}}1/q<\infty`$. We claim

```math
\sum_{\substack{a\le X\\a\text{ \(S\)-smooth}}}|b(a)|^2=o((\log X)^2).
```

If not, let $`X\to\infty`$ along a sequence with lower bound $`\delta(\log X)^2`$. Put $`r=e^{-1/X}`$ and $`Y_X(\theta)=\mathrm{Re}\log H(re^{i\theta})/\log X`$, where $`\theta`$ is uniform. The uniform logarithm bound gives $`|Y_X|\le C`$. Retain only terms with $`m\le L`$ in its Fourier series and denote the truncation by $`Y_{X,L}`$. The $`m=1`$ terms and Parseval give $`c\le\mathrm{Var}(Y_{X,L})\le C'`$, with $`c>0`$ independent of $`L`$. The discarded square norm is $`O(1/L)`$ uniformly, using $`r^{2am}\le r^{2a}`$ and $`\sum_{m>L}m^{-2}=O(1/L)`$.

For fixed $`L`$, the nonzero signed frequencies of $`Y_{X,L}`$ are units in the multiplicative group generated by $`-1`$, the primes in $`S`$, and the primes at most $`L`$. Its complex coefficients $`a_n`$ have uniformly bounded $`\ell^2`$ norm and maximum $`O(1/\log X)`$. In the $`2q`$-th moment, partition a signed frequency tuple summing to zero into minimal zero-sum blocks. A block of size $`k\ge3`$ has finitely many projective patterns by the $`S`$-unit theorem, dividing the equation by minus one entry. For a fixed pattern $`n_i=\rho_i n_1`$ its contribution in absolute value is at most $`\|a\|_\infty^{k-2}\|a\|_2^2`$, by Cauchy–Schwarz on the first two frequencies as their common scale varies. Thus blocks of size at least three give $`o(1)`$, even after summing over the other blocks and the finitely many partitions. The pair blocks give $`(2q-1)!!\,\mathrm{Var}(Y_{X,L})^q`$, with an $`o(1)`$ error because overlap of different pairings requires a repeated absolute frequency and then costs $`\sum_n |a_n|^4\le\|a\|_\infty^2\|a\|_2^2`$.

Choose $`q`$ so $`(2q-1)!!\,c^q>2(C+1)^{2q}`$. Cauchy–Schwarz on the portion above $`|Y_{X,L}|=C+1`$, using the $`2q`$-th moment lower bound and $`4q`$-th moment upper bound, gives $`\mathbb P(|Y_{X,L}|>C+1)\ge\delta_0>0`$ for large $`X`$ at fixed $`L`$. The bound $`\delta_0`$ can be taken independent of $`L`$ by the uniform upper and lower bounds on the variances. On that event $`|Y_{X,L}-Y_X|>1`$, which contradicts the discarded square norm $`O(1/L)`$ for sufficiently large fixed $`L`$. This proves the claim.

Finite Möbius inversion on the $`S`$-smooth indices now gives $`\sum_{n\le X}|e(n)|^2=o((\log X)^2)`$. A rank-two coefficient piece with a nonzero constant would already contribute a positive multiple of $`T^2`$ in valuation balls of radius $`T`$. Hence such pieces are excluded. Only lines and points remain.

The remaining lattice pieces are arithmetic rays or finite sets. Grouping by primitive nonnegative direction gives

```math
E=E_0+\sum_{\mathbf u}E_{\mathbf u},\qquad
E_0\in\mathbb Z[\mathbf x],\qquad
E_{\mathbf u}=\frac{N_{\mathbf u}(\mathbf x)}{M_{\mathbf u}(\mathbf x^{\mathbf u})}.
```

The $`N_{\mathbf u}`$ are integral polynomials. For one direction a common denominator for its geometric rays divides some $`1-x^J`$. After reduction every denominator factor of the group survives in $`E`$, since Laurent cyclotomic factors of distinct primitive directions are coprime. Thus the groups are regular at $`\mathbf1`$, and $`M_{\mathbf u}(1)`$ is a positive integer. The groups' factors of value greater than 1 are precisely the corresponding factors of $`D`$. Write $`d_{\mathbf u}=M_{\mathbf u}(1)`$; their product is $`d=D(\mathbf1)`$.

## 4. Radial tails force one direction

Every orthant coefficient tail of $`E`$ can be evaluated rationally at $`\mathbf1`$. For a direction group, first split its numerator into cosets of $`\mathbb Z\mathbf u`$. Each resulting ray series has the same denominator regular at 1. Restricting it to a rectangular orthant keeps or discards the whole ray, or truncates finitely many coefficients. For projections of $`E`$ to variable subsets $`I`$ this reasoning also justifies rational specialization. Section 1 gives

```math
G_I=(-1)^{|I|}\Bigl(\prod_{p\in I}x_p\Bigr)E_I.
```

Telescoping the differences on each coordinate face yields

```math
f_S(\mathbf j)=\sum_{I\subseteq S}(-1)^{|I|}
\sum_{\substack{v_p<j_p\\p\in I}}[\mathbf x_I^{\mathbf v_I}]E_I.
```

The empty-set term is $`E(\mathbf1)=-1/d`$. Inclusion–exclusion identifies the displayed sum with the rational value of the orthant tail at $`\mathbf v\ge\mathbf j`$. In particular all these tail values are at least $`-1/d`$. This argument applies before knowing that a weight 1 occurs.

For any direction with $`u_r>0`$, project $`E_{\mathbf u}`$ to one coordinate $`r`$. This gives an integral univariate series $`J_{\mathbf u,r}(x)`$, because each coordinate slice of its finitely many rays is finite. Its denominator divides $`1-x^L`$ for some $`L`$, and it is regular at 1. Its tails

```math
T_{\mathbf u,r}(j)=J_{\mathbf u,r}(1)-\sum_{a<j}[x^a]J_{\mathbf u,r}
```

are eventually periodic of mean zero. This follows also from their generating function $`(J_{\mathbf u,r}(1)-xJ_{\mathbf u,r}(x))/(1-x)`$. A nonzero late periodic part has a value at most $`-1/d_{\mathbf u}`$, since all tail values are multiples of $`1/d_{\mathbf u}`$.

Suppose at least two directions have $`d_{\mathbf u}>1`$. Then every $`d_{\mathbf u}<d`$. There is some direction with $`E_{\mathbf u}(\mathbf1)`$ nonintegral since their sum with $`E_0(\mathbf1)`$ is $`-1/d`$. Choose $`r`$ where that direction has positive coordinate. Call a direction active at $`r`$ if its $`r`$-coordinate is positive and its tail in the displayed formula is nonzero at some late index. The chosen direction is active. Among active directions choose $`\mathbf u`$ maximal in the componentwise order on the normalized vectors $`\mathbf u/u_r`$. Fix $`j_r`$ arbitrarily large in a phase giving $`T_{\mathbf u,r}(j_r)\le-1/d_{\mathbf u}`$.

For $`s\ne r`$ with $`u_s>0`$, choose $`j_s/j_r`$ just below $`u_s/u_r`$; set $`j_s=0`$ when $`u_s=0`$. For each other active direction $`\mathbf v`$ its normalization has a strictly smaller entry at some $`s`$, by maximality and distinctness. Choose the ratios high enough that at least one such entry lies below $`j_s/j_r`$ for each competitor. Make the choices generic to avoid ties among controlling coordinates. In a sufficiently small open box of ratios, the orthant cutoff in any surviving ray of a given direction is controlled by one fixed coordinate: it maximizes $`j_s/v_s`$ among positive constraints. For large $`j_r`$, the strict gaps dominate all finite ray offsets in this comparison. Directions having zero in a positive constraint coordinate eventually contribute zero. For $`\mathbf u`$ the controller is $`r`$, while for every other active direction it is another coordinate. An inactive $`r`$-controlled direction contributes zero for large $`j_r`$.

For each varying coordinate choose a consecutive interval of integers inside the box with length a common multiple of the relevant periods. Several competing directions may have that same controlling coordinate; take the common period across all of them. Each direction controlled by that coordinate has mean zero. The finite polynomial part vanishes because $`j_r`$ is large. Thus the average of the total tail over the box is at most $`-1/d_{\mathbf u}<-1/d`$, contradicting the lower bound on every tail. Consequently a single direction accounts for every factor of $`D`$ with value greater than 1 at $`\mathbf1`$.

## 5. Classification and construction

Let $`\mathbf u`$ be the single direction just obtained. The product of its factors of value greater than 1 divides $`D`$ and evaluates to $`d`$. Slice $`D`$ by the cosets modulo $`\mathbb Z\mathbf u`$. The factor divides each slice. Every nonzero slice has a positive coefficient sum divisible by $`d`$, so there is just one. In that slice the smallest exponent vector attains the coordinatewise minima since $`\mathbf u\ge0`$, and those minima are zero by gcd 1. Thus the weights are powers of $`b=\prod_p p^{u_p}`$, including a 1.

Choose $`p\mid b`$. Since $`D`$ now has only this one direction, the Euler series has a finite union of forward rays in that direction after expansion, and its one-coordinate projection to $`p`$ has integral coefficients. The radial orders at primitive $`p^j`$-th roots are its tails and lie in $`-1/d+\mathbb Z`$. Let $`h_j=f(p^j)+1/d\ge0`$. For large $`j`$ the radial recurrence becomes

```math
\sum_i h_{\max(j-v_p(k_i),0)}=1.
```

If a weight repeated, the corresponding $`h_j`$ values would eventually be zero, since they are nonnegative integers and occur at least twice in each sum. Then all terms would eventually vanish, a contradiction. So the exponents form a set $`B`$ containing zero.

At primitive $`b^j`$-th roots define $`g_j=f(b^j)+1/d`$, with $`g_0=0`$. The recurrence becomes $`\sum_{i\in B}g_{\max(j-i,0)}=1+s_{b^j}`$ for $`j\ge1`$. Induction using the unique exponent zero makes $`g_j`$ a nonnegative integer. Thus $`g_{i+1}`$ gives a multiset of nonnegative positions whose translates by $`B`$ cover every position and cover it once eventually. Using each chosen position just once preserves coverage and eventual uniqueness. Beyond the finite exceptional region the Boolean membership sequence obeys a deterministic recurrence with memory $`\max B`$, so is periodic. Repeating the tail in both directions gives a tiling by translations and hence a finite cyclic tiling. The same finite-state recurrence gives a terminating algorithm to decide the tiling condition.

Conversely, from a finite cyclic complement take its periodic lift to nonnegative positions, and add each of the finitely many initially uncovered positions themselves, using $`0\in B`$. The resulting set $`T`$ of positions has multiplicity $`m_j=\#\{(i,t)\in B\times T:i+t=j\}`$ at least one for every $`j`$, and equal to one eventually. Let $`A_0`$ consist of all nonnegative integers with base-$`b`$ digits allowed at positions $`T`$ and zero elsewhere. For its generating series $`\mathcal F`$,

```math
\prod_{i\in B}\mathcal F(z^{b^i})
=\frac{1}{1-z}\prod_{j\ge0}
(1+z^{b^j}+\cdots+z^{(b-1)b^j})^{m_j-1}.
```

The product on the right is finite, giving an eventual positive constant. Translating $`A_0`$ by 1 gives the required positive set. This completes the existence classification in every length.

## Corollary for every representing set

For each normalized solution $`F`$, some $`L\ge1`$ satisfies $`F(z)/F(z^{b^L})\in\mathbb Q(z)`$, where $`b`$ can be taken from the primitive common direction. In fact every reduced denominator factor of $`E`$ now has that one direction and the denominator is squarefree by the ray decomposition. It divides $`1-\mathbf x^{L\mathbf u}`$ for some $`L`$, so $`(1-\mathbf x^{L\mathbf u})E`$ is an integral polynomial. This is the Euler exponent polynomial of $`H(z)/H(z^{b^L})`$, making that ratio cyclotomic rational. Multiplying by $`U(z)/U(z^{b^L})`$ proves the stated rationality.

In particular, every representing set in the theorem is base-$`b`$ automatic. Its generating series satisfies a $`b`$-Mahler equation and has coefficients in the finite set $`\{0,1\}`$, so the theorem of [Adamczewski–Bell–Smertnig](https://doi.org/10.4171/JEMS/1244) applies. There is also a direct proof in this setting.

Put $`\beta=b^L`$, $`W_H(z)=H(z)/H(z^\beta)`$, and let $`C=(1-\mathbf x^{L\mathbf u})E`$ be its finite Euler polynomial. At a root of unity of order $`n`$ coprime to $`b`$, the order of $`W_H`$ is the sum of its Euler coefficients at multiples of $`n`$. This is zero: specialize $`C`$ to the variables for primes dividing $`n`$, setting the others to 1. The factor $`1-\mathbf x^{L\mathbf u}`$ becomes zero and the reduced denominator of $`E`$ becomes a nonzero constant. If $`n`$ has any prime outside $`S`$, the order sum is empty instead. Thus each reduced denominator factor of $`W_H`$ is $`\Phi_r^m`$ with $`\gcd(r,\beta)>1`$. Choose $`p_r\mid\gcd(r,\beta)`$ and set $`M_r=r/p_r`$. Then $`\Phi_r`$ divides $`(1-z^{\beta M_r})/(1-z^{M_r})`$.

Let $`V=\prod_r(1-z^{M_r})^m`$, using the multiplicity $`m`$ for each factor. Put $`G=H/V`$, so $`F=UVG`$, $`G(0)=1`$, and $`G(z)/G(z^\beta)=W_H(z)V(z^\beta)/V(z)=W_G(z)`$ is a polynomial. Under digit section $`\Lambda_j`$, a series $`A(z)G(z)`$ maps to $`\Lambda_j(AW_G)(z)G(z)`$. Take an integer $`D_0\ge\deg(UV)`$ with $`(\beta-1)D_0\ge\deg W_G`$. The operation preserves the space of $`A(z)G(z)`$ with $`\deg A\le D_0`$. Its series are determined by their first $`D_0+1`$ coefficients. The kernel subsequences of $`F`$ have Boolean coefficients, so at most $`2^{D_0+1}`$ distinct series occur in its $`\beta`$-kernel. Finiteness of the $`b`$-kernel follows by splitting its depths into multiples of $`L`$ and a bounded remainder. Translating the set by its minimum also preserves this property, either by the same construction with $`z^{\min A}UV`$ or by closure of automatic sequences under a fixed shift.

The [constant-count supplement](weighted-representations-constants.md) uses this structure to classify every attainable eventual count.

## Reviewer's expansions (verification campaign)

These notes spell out steps that the text above states in one sentence. They add no new hypotheses.

**E1 (Section 1, the identity $`G_S=(-1)^m(\prod_px_p)E`$).** In valuation coordinates the radial recurrence reads $`D(\mathbf T)f_S=s_S`$, where $`\mathbf T^{\mathbf w}`$ is the clipped shift $`g\mapsto g(\max(\mathbf j-\mathbf w,\mathbf 0))`$, because $`v_p(n/\gcd(n,k_i))=\max(j_p-v_p(k_i),0)`$. Clipped shifts in different coordinates commute with each other and with $`\Delta_S=\prod_p(1-T_p)`$, so $`D(\mathbf T)(\Delta_Sf_S)=\Delta_Ss_S`$. The array $`g=\Delta_Sf_S`$ vanishes whenever some $`j_p=0`$ (there $`(1-T_p)`$ annihilates), and on such arrays $`\mathbf T^{\mathbf w}`$ is the ordinary shift, i.e. multiplication of the generating series by $`\mathbf x^{\mathbf w}`$. Since $`s_S(\mathbf j)=\sum_{\mathbf v\ge\mathbf j}e_R(\mathbf v)`$ is an orthant tail, $`\Delta_Ss_S(\mathbf j)=(-1)^me_R(\mathbf j-\mathbf 1)`$ for $`\mathbf j\ge\mathbf 1`$ and $`0`$ on the faces. Hence $`D\,G_S=(-1)^m\mathbf x^{\mathbf 1}E_R=(-1)^m\mathbf x^{\mathbf 1}DE`$, and $`G_S=(-1)^m\mathbf x^{\mathbf 1}E`$ because $`\mathbb Q[[\mathbf x]]`$ is a domain and $`D\ne0`$. In particular $`e(\mathbf v)=(-1)^m(\Delta_Sf_S)(\mathbf v+\mathbf 1)`$ is bounded, and the identity does not depend on the subsequence used to define $`f`$. The same computation on a subset $`I`$ gives $`D_IG_I=(-1)^{|I|}\mathbf x_I^{\mathbf 1}E_{R,I}`$. Here $`D_I(\mathbf 0)`$ may vanish, but $`E_I:=(-1)^{|I|}\mathbf x_I^{-\mathbf 1}G_I`$ is a formal power series and equals, in the fraction field, the specialization $`E_{R,I}/D_I`$ of the rational function $`E`$ at $`x_p=1`$ $`(p\notin I)`$. This specialization is legitimate since $`D_I(\mathbf 1)=d\neq0`$.

**E2 (Section 3, moments).** Write $`Y=Y_{X,L}=\sum_\nu a_\nu e^{i\nu\theta}`$ over signed frequencies $`\nu`$ in the finitely generated group $`\Gamma=\langle-1,\ p\in S,\ \ell\le L\rangle\subset\mathbb Q^\times`$. Then $`\mathbb E[Y^{2q}]=\sum\prod_ia_{\nu_i}`$ over $`2q`$-tuples with $`\sum\nu_i=0`$. Every such tuple splits, by repeatedly removing a minimal vanishing subsum, into blocks with no vanishing proper subsum. Blocks of size one cannot occur. Tuples that admit no split into pairs $`\{\nu,-\nu\}`$ have a block of size $`k\ge3`$. After division by $`-\nu_k`$ such a block is a nondegenerate solution of $`y_1+\cdots+y_{k-1}=1`$ in $`\Gamma`$. By the subspace/unit-equation theorem ([Evertse–Schlickewei–Schmidt 2002, Theorem 1.1](https://annals.math.princeton.edu/2002/155-3/p04)) there are finitely many of these, so finitely many ratio patterns. Bound these tuples in absolute value by a sum over set partitions into blocks and over patterns. A block of size $`k\ge3`$ with a fixed pattern contributes at most $`\|a\|_\infty^{k-2}\|a\|_2^2`$ (Cauchy–Schwarz in its first two entries), and every other block contributes $`O(1)`$. So these tuples contribute $`O_{q,L}(\|a\|_\infty)=o(1)`$ as $`X\to\infty`$, since $`\|a\|_\infty=O(1/\log X)`$ and $`\|a\|_2=O(1)`$. The pairable tuples contribute $`(2q-1)!!(\sum_\nu|a_\nu|^2)^q`$ up to tuples admitting two different pairings, which force three equal absolute frequencies and are again $`o(1)`$. The order of quantifiers is: $`c,C,C'`$ (independent of $`L`$) $`\to q\to\delta_0\to L`$ (so that the discarded mass $`O(1/L)<\delta_0`$) $`\to X\to\infty`$ along the bad sequence.

**E3 (Section 4, "rational value" of a tail).** Split each direction group into its cosets modulo $`\mathbb Z\mathbf u`$. On one coset $`\mathbf w+\mathbb Z\mathbf u`$ the coefficients form, along $`k\ge k_0`$, an eventually periodic sequence whose rational generating function is regular at $`1`$. Equivalently the periodic part has mean zero, and its Abel sum equals the value of that rational function at $`1`$. Any orthant $`\{\mathbf v\ge\mathbf j\}`$ meets the coset in a tail or the empty set, because $`\mathbf u\ge\mathbf0`$. The "rational value" of an orthant tail is the sum of these Abel sums over the finitely many cosets, plus the finite polynomial part. Abel summation is linear and compatible with finite modifications, so the inclusion–exclusion identifying $`f_S(\mathbf j)`$ with the rational value of $`\sum_{\mathbf v\ge\mathbf j}e(\mathbf v)`$ holds coset by coset. Hence every such rational tail value is $`\ge-1/d`$. In the box argument, the tail of the direction group $`\mathbf v\ne\mathbf u`$ depends, in the chosen box, only on its controlling coordinate $`j_s`$, and as a function of $`j_s`$ it is the eventually periodic mean-zero sequence $`T_{\mathbf v,s}`$. Averaging over full periods of each varying coordinate therefore removes every competitor, while $`j_r`$ is kept fixed.

**E4 (Section 5, one coset).** Let $`\Phi=\Psi(\mathbf x^{\mathbf u})`$ be the product of the factors of $`D`$ with value $`>1`$ at $`\mathbf 1`$; it is primitive, so $`D=\Phi Q`$ with $`Q\in\mathbb Z[\mathbf x]`$ by Gauss's lemma. Splitting $`Q=\sum_\kappa Q_\kappa`$ by cosets $`\kappa`$ of $`\mathbb Z\mathbf u`$ gives $`D_\kappa=\Phi Q_\kappa`$, since multiplication by a polynomial in $`\mathbf x^{\mathbf u}`$ preserves cosets. Thus $`d=\Phi(\mathbf1)`$ divides $`D_\kappa(\mathbf1)`$, the number of weights whose valuation vector lies in $`\kappa`$. These numbers are positive for nonempty cosets and add up to $`d`$, so only one coset is nonempty.

## Prior work and what is new (verification campaign)

| Ingredient / special case | Source (checked) | Relation to this file |
|---|---|---|
| The question | [Sárközy–Sós 1997, Problem 7.1, p. 145](https://users.renyi.hu/~sos/1997_On_additive_representation_functions.pdf#page=17) | Positive-coefficient case answered here. |
| $`(1,1)`$ impossible; $`(1,k)`$, $`k\ge2`$, possible with count 1 | Erdős–Turán, Dirac; Moser 1962 (as recalled in [Rué–Spiegel §1](https://arxiv.org/abs/1802.07597) and [Kiss–Sándor §1](https://arxiv.org/abs/2303.09878)) | Special case $`d=2`$. |
| $`2\le k_1\le k_2`$ impossible | [Cilleruelo–Rué 2009, Theorem 1.1](https://doi.org/10.1112/blms/bdn123) | Special case $`d=2`$; same generating-function/cyclotomic starting point. |
| Common divisor $`>1`$ of the multiplicities impossible | [Rué 2013, Theorem 1](https://doi.org/10.1016/j.ejc.2013.05.017) | Recovered by the content argument of Section 2. |
| Prime power dividing the least weight but no other weight impossible | [Li–Ma 2011, Theorem 1.2](https://arxiv.org/abs/1108.5832) | Special case (no weight 1). Li–Ma §7 conjectures that only $`(1,k,\ldots,k^m)`$ work. That conjecture is false (see below). |
| Squarefree products of pairwise coprime $`q_j\ge2`$ (in particular pairwise coprime weights $`\ge2`$) impossible | [Rué–Spiegel 2020, Theorem 1.1](https://arxiv.org/abs/1802.07597) | Special case (no weight 1). Their §5 leaves lists containing $`1`$ open (first case $`(1,1,2)`$), names $`(1,2,6)`$, $`(1,2,8)`$ as candidates, and states Conjecture 5.1 (only $`(1,k,\ldots,k^{d-1})`$). This file decides all three named lists as impossible. Conjecture 5.1 is false: e.g. $`(1,2,32)`$ (constant 4) and $`(1,2,16,32)`$ (constant 1). |
| Exact count 1 at every $`n\ge0`$ | [Kiss–Sándor 2025, Theorem 1.1](https://doi.org/10.1016/j.jcta.2025.106007) | Classifies the zero-excess case; it already gives counterexamples to Conjecture 5.1, e.g. $`(1,2,16,32)`$. |
| Bounded (not constant) counts from cyclic tilings of one prime valuation; digit-support separation | [Táfula 2026, Theorem 1.2, Lemmas 3.1–3.2](https://arxiv.org/abs/2609.11848) | Same tiling/digit idea as the sufficiency half; Táfula proves boundedness only and remarks that eventual constancy is more rigid. |
| Unit equations, multivariate Kronecker, finite-valued Mahler series | [Evertse–Schlickewei–Schmidt 2002](https://annals.math.princeton.edu/2002/155-3/p04); [Smyth, Proposition 5 (Boyd 1981)](https://www.maths.ed.ac.uk/~chris/papers/Smyth_MMeasure_submit010816.pdf); [Adamczewski–Bell–Smertnig 2023](https://doi.org/10.4171/JEMS/1244) | Tools. |

**What is new.** No earlier source located classifies the positive lists admitting an eventually constant ordered count in arity $`d\ge3`$. The searches are listed in the [review report](../../review/reports/p3a.md). The necessity half (a common integral base with distinct exponents tiling a cyclic group) is new as far as we found. It contains all the impossibility theorems above and disproves Rué–Spiegel Conjecture 5.1 and the Li–Ma conjecture. The sufficiency half is a short digit construction close to Kiss–Sándor and Táfula. The binary case is old.

## Reproducibility (verification campaign)

The classification proof uses no computation (computation role for this file: NONE). Independent SANITY-ONLY checks are run by `python3 checks/p3a_positive_weights_check.py`, documented in [`checks/REPLAY-P3a.md`](checks/REPLAY-P3a.md). They cover tilings, the excess sets, the explicit constructions and a finite-window exhaustive search on non-admissible lists.
