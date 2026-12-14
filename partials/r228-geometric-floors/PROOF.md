# Geometric floors: almost-everywhere strong completeness below 1.543689…

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r228.md)

**Partial result on [Erdős–Graham 349](https://www.erdosproblems.com/349).** Write $`\kappa=1.543689\ldots`$ for the root greater than one of $`\kappa^3(\kappa-1)=2`$. Use positive values of $`\lfloor t\alpha^n\rfloor`$, $`n\ge1`$. Strong completeness means that every sufficiently large integer is representable by distinct remaining values after any finite deletion.

* For **every fixed base** $`1<\alpha<\kappa`$, the sequence is strongly complete for Lebesgue-almost every $`t>0`$.
* For **every fixed multiplier** $`t>0`$, it is strongly complete for Lebesgue-almost every $`1<\alpha<\kappa`$.

These statements permit the null set to depend on the fixed parameter. Neither follows by Fubini from a full-measure result in the plane. No common exceptional set in one coordinate independent of the other, nor any all-pairs classification, is asserted.

Below $`\sqrt 2`$ we give finer parity and packing-dimension bounds in this file. For the larger bases use the separate proofs for [each fixed multiplier](FIXED-MULTIPLIER.md) and [each fixed base](FIXED-BASE.md), writing $`q`$ for $`\alpha`$. The latter includes $`q=\sqrt2`$ (a known case), and uses the [finite exact checker](check-geometric-centering-fixed-base.py). The two proofs obtain an **integer difference of one** between two rounded subset sums. The required witnesses have different constructions according to which parameter can vary.

## Prior work and what is new

The [Cinna Davis collection](https://github.com/1337isnot1337/solved-conjectures/blob/d93f38b10e8cad3f7406a54c7878c669cf39a2ae/results/erdos-349-geometric-completeness/single-ray.md) gives a **stronger countability conclusion for the parity criterion** for $`1<\alpha<\rho`$, $`\rho^3=\rho+1`$ ($`\rho=1.324717\ldots`$). It also gives deterministic results for algebraic bases there. The sectional contribution below $`\sqrt 2`$ is the extension through $`\rho\le\alpha<\sqrt2`$ as a whole, not a claim to improve countability on the smaller interval. Earlier work in the same collection obtains [dense $`G_\delta`$ sets of bases for fixed multipliers, and thin exceptional sets of multipliers on a dense family of algebraic bases](https://github.com/1337isnot1337/solved-conjectures/blob/439275a2f4e5e79f402a78c780c3455b35bde66f/research/erdos-349-geometric-completeness/generic-bases.md), as well as [all multipliers at special bases including $`\rho`$](https://github.com/1337isnot1337/solved-conjectures/blob/439275a2f4e5e79f402a78c780c3455b35bde66f/research/erdos-349-geometric-completeness/trinomial-carries.md).

For larger bases the same collection’s [Komornik argument](https://github.com/1337isnot1337/solved-conjectures/blob/d93f38b10e8cad3f7406a54c7878c669cf39a2ae/results/komornik-upper-gaps/sparse-remainders.md) supplies the threshold $`\kappa`$, sparse digit rule and real gap method. Its vanishing-gap result for unrounded real powers at almost every base does not give exact integer representations after rounding. Nor does it allow the base to be prescribed. The endpoint $`\sqrt2`$ is covered for every multiplier by the [dyadic-root deduction from Kruer and Kohlmeyer’s two-ray theorem](https://erdosproblems.ai/wiki/research/leads/dyadic_root_floor_completeness).

## The parity and packing-dimension theorem below the square root of two

For $`1<\alpha<\sqrt2`$ and $`t>0`$, set

```math
a_n=\lfloor t\alpha^n\rfloor,\qquad n=1,2,\ldots .
```

For a collection $`A`$ of positive integers, $`S(A)`$ denotes its finite subset sums, including zero. We use distinct numerical values, ignoring initial zeros. The proofs also work with distinct indices, the convention of the original problem: the necessity argument for parity is identical, and the sufficiency arguments need only a tail of distinct positive values and at most one earlier odd term. Complete means that $`S(A)`$ contains every sufficiently large integer, and strongly complete means complete after every finite deletion.

**Theorem.** There is a set $`E`$ in this parameter domain such that

```math
\dim_P E\le 1,\qquad
\dim_P\{t:(\alpha,t)\in E\}=0\quad\text{for every fixed }\alpha,\qquad
\dim_P\{\alpha:(\alpha,t)\in E\}=0\quad\text{for every fixed }t.
```

Here $`\dim_P`$ is packing dimension. For every pair outside $`E`$, simultaneously after every finite deletion, the remaining sequence is complete **if and only if it contains an odd term**. In particular the original sequence is strongly complete if and only if it has infinitely many odd terms.

Moreover, with $`d=\log(31)/\log(32)<1`$, the set of pairs that fail strong completeness has packing dimension at most $`1+d`$ jointly and at most $`d`$ on **every** fixed-parameter section. In particular, for either parameter fixed, almost every value of the other gives strong completeness.

The same assertions hold if numbering begins at zero, with the parity test applied to the sequence actually used. We do not assert that the dimension-zero exceptional sections are countable or that parity suffices on them.

### Relation to the single-ray question

The classification question is on [p. 57 of Erdős and Graham (1980)](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=53). The single-ray result cited above uses [Fan's strong-completeness methods](https://arxiv.org/abs/2607.14071) and gives the fixed-base porosity estimate used below. An [earlier Davis collection carry argument](https://github.com/1337isnot1337/solved-conjectures/blob/439275a2f4e5e79f402a78c780c3455b35bde66f/research/erdos-349-geometric-completeness/modular-classification.md) gives a finite-modulus test for every multiplier on a dense family of special bases below $`\sqrt2`$. We adapt that idea in the signed-overlap case. The parity obstruction is real: see the Salem-base construction of [Geneson, Theorem 9](https://arxiv.org/abs/2609.25107), using [Dubickas (2006)](https://doi.org/10.1017/S0017089506003090).

The proof uses a full-dimension self-similar set, not a second bounded-gap set. Removing any one of several periodic digit classes leaves exponentially many distinct rounded subset sums at the correct exponential rate. Failure of long progressions forces **each** missing class to admit its own almost-resonant frequency. Counting these simultaneous possibilities one digit at a time gives zero-dimensional sections.

## 1. Reduction to long progressions

Write $`\beta=\alpha^2\in(1,2)`$ and split into even and odd indices:

```math
b_i=\lfloor t\beta^i\rfloor,\qquad c_i=\lfloor t\alpha\beta^i\rfloor.
```

We may always pass to tails. The subset sums of every tail of the $`c_i`$ have bounded successive gaps. Indeed, the sum of preceding terms in the tail divided by the next term tends to $`1/(\beta-1)>1`$. When a term $`x`$ is adjoined to a finite prefix of total $`T`$, the two copies of its sumset have hulls $`[0,T]`$ and $`[x,x+T]`$; the largest gap is at most the maximum of the old largest gap and $`x-T`$. This proves the assertion by induction, starting with one term.

It suffices to show outside $`E`$ that each tail of the $`b_i`$ has subset sums containing arbitrarily long arithmetic progressions of difference two. In fact, reserve one odd term $`w`$ if present after deletion, then pass to tails of both streams beyond the reserved term and all deletions and repetitions. A progression $`B+2j`$, $`0\le j\le L`$, from the even-index stream, together with its translate by $`w`$, covers every integer in $`[B+w,B+2L]`$. Choose $`L`$ so this interval is longer than the gap bound for the odd-index stream. Adding that stream's subset sums gives every sufficiently large integer. Conversely, if no odd term is present, all sums are even. This argument also shows that a tail consisting entirely of even terms represents every sufficiently large even integer once the progression assertion holds.

We work in the $`(\beta,t)`$ coordinates. The change back to $`(\alpha,t)`$ is bi-Lipschitz in this domain. We use countable stability of packing dimension and its upper bound by upper box dimension on bounded sets.

## 2. A simultaneous resonance estimate

Localize to a compact rectangle

```math
1<u\le\beta\le v<2,\qquad 0<T\le t\le U<\infty .
```

Fix an integer $`m\ge2`$ and $`0<\eta<1/8`$. Write $`\|\cdot\|`$ for distance to the nearest integer and put

```math
K_\eta=\{\theta\in\mathbb R/\mathbb Z:
\mathrm{dist}(\theta,\{0,1/2\})\ge\eta\}.
```

Choose $`0<\epsilon<1/4`$ with $`(1+2v^m)\epsilon<\eta/8`$.

**Lemma.** Consider pairs for which, for every sufficiently large multiple $`n`$ of $`m`$, one can choose frequencies $`\theta_0,\dots,\theta_{m-1}\in K_\eta`$, depending on $`n`$, with

```math
\#\{1\le i\le n:\|b_i\theta_{i\bmod m}\|>\epsilon\}=o(n).\qquad\text{(1)}
```

This set has packing dimension zero on every fixed-parameter section and at most one jointly.

**Proof.** Record the integers $`b_i`$ and nearest integers $`k_i`$ to $`b_i\theta_{i\bmod m}`$, taking representatives in $`[0,1)`$ for the frequencies and a fixed tie convention. In counting joint parameters, first restrict $`t`$ to a strip of length at most $`v^{-n}`$. With fixed $`t`$ we need only one such strip. With fixed $`\beta`$ we will use no strips.

First, given $`b_{i-1}`$, the possible values of $`b_i`$ lie in a string of at most three consecutive integers for every sufficiently large $`i\le n`$. For fixed $`\beta`$ this follows from $`x_i=\beta x_{i-1}`$, where $`x_i=t\beta^i`$. Otherwise, in one strip use

```math
x_i=f_i(x_{i-1},t),\qquad f_i(x,t)=x^{i/(i-1)}t^{-1/(i-1)}.
```

Along the segment joining two possible inputs, $`x/t\le v^{i-1}`$, so $`|\partial_x f_i|\le iv/(i-1)`$ and $`|\partial_t f_i|\le v^i/(i-1)`$. The input $`x`$ varies by at most one. Thus $`x_i`$ varies by at most $`iv/(i-1)+1/(i-1)<2`$ for all large $`i`$. All starting cutoffs here can be chosen uniformly on the rectangle.

Second, put $`j=i-m`$. For $`i`$ sufficiently large, $`b_i/b_j\le 2v^m`$ and $`b_j>0`$. If neither $`i`$ nor $`j`$ is exceptional in (1), then

```math
\left|k_i-b_i\frac{k_j}{b_j}\right|\le(1+2v^m)\epsilon<\eta/8.
```

Also $`\|h k_j/b_j\|\ge\eta/2`$ for $`h=1,2`$, since $`\theta_{i\bmod m}\in K_\eta`$ and $`|k_j/b_j-\theta_{i\bmod m}|\le 1/(2b_j)`$. Of the three consecutive possibilities for $`b_i`$, at most **one** can satisfy the displayed inequality: two choices would contradict this separation for their difference. Its $`k_i`$ is then unique. Even without either goodness assumption the same estimate with $`1/2`$ instead of $`\epsilon`$ bounds the number of possible pairs $`(b_i,k_i)`$ given the prefix by a constant $`A=A(m,v)`$. The finitely many starting labels have boundedly many choices.

For $`0<\delta<1/2`$, suppose (1) has at most $`\delta n`$ exceptions. Specify their locations. At most $`2\delta n`$ later positions have either $`i`$ or $`i-m`$ exceptional. The number of records per strip, or with either parameter fixed, is therefore bounded by

```math
C\sum_{j\le\delta n}\binom nj A^{2j}
\le \exp\big(n(H(\delta)+2\delta\log A)+o(n)\big),
```

where $`H(p)=-p\log p-(1-p)\log(1-p)`$.

Each record lies in a box of diameter $`O(u^{-n})`$. Indeed $`b_n`$ is specified; with $`\beta`$ fixed, this fixes $`t`$ to an interval of length $`\beta^{-n}`$. In the strip case, variation in $`t`$ contributes at most one to $`x_n`$ at fixed $`\beta`$, while $`\partial_\beta(t\beta^n)\ge Tnu^{n-1}`$. Jointly there are $`O(v^n)`$ strips.

For each fixed starting threshold after which the $`\delta n`$ bound holds at all multiples of $`m`$, these estimates bound upper box dimension by

```math
\frac{H(\delta)+2\delta\log A}{\log u}
\quad\text{on sections},\qquad
\frac{\log v+H(\delta)+2\delta\log A}{\log u}
\quad\text{jointly}.
```

Successive scales $`u^{-n}`$ used here have constant ratio $`u^{-m}`$. Take a countable union over thresholds and let $`\delta\downarrow0`$. For the joint statement, subdivide the base interval so $`\log v/\log u`$ is arbitrarily close to one, keeping the original $`\epsilon`$, which still works on each smaller rectangle. This proves the lemma. $`\square`$

## 3. Large sumsets after removing a periodic class

First suppose $`\beta`$ is not a root of a nonzero polynomial with coefficients in $`\{-1,0,1\}`$. Choose $`m`$ large enough that $`2^{m-1}>v^m`$. For a fixed starting index $`N`$ and a multiple $`n`$ of $`m`$, let

```math
C_{r,n}=\{i:N\le i\le n,\ i\not\equiv r\bmod m\},
\qquad D_{r,n}=[N,n]\cap\mathbb Z\setminus C_{r,n}.
```

Write $`S_{r,n}`$ for the subset sums of the $`b_i`$ at indices in $`C_{r,n}`$. We claim

```math
|S_{r,n}|=\beta^n\exp(o(n)).\qquad\text{(2)}
```

Consider the compact set

```math
F_r=\left\{\sum_{\substack{j\ge0\\ j\not\equiv-r\bmod m}} e_j\beta^{-j}:e_j\in\{0,1\}\right\}.
```

Grouping digits in blocks of $`m`$ makes it the attractor of $`2^{m-1}`$ similarities, each of ratio $`\beta^{-m}`$, with translations the allowed first-block sums. No two different words give the same similarity. Lengths must agree by the contraction ratio, and a coincidence of translations would yield a forbidden signed polynomial after clearing denominators.

We use the exact-overlaps dimension theorem, [Kittle–Kogler, Theorem 1.1](https://arxiv.org/pdf/2610.10511#page=2) (also announced independently in [paper 148](https://github.com/openai/math/blob/main/preprints/The-entropy-rate-dimension-formula-for-self-similar-measures-on-the-line-September-24-2026/main.pdf)). With uniform weights the entropy of length-$`k`$ compositions is exactly $`k(m-1)\log 2`$, since all are distinct. The self-similar measure on $`F_r`$ thus has dimension

```math
\min\left(1,\frac{(m-1)\log 2}{m\log\beta}\right)=1,
```

so $`\dim_H F_r=1`$.

For clarity about this input, [Hochman (2014), Theorems 1.5, 1.7 and 1.8](https://arxiv.org/pdf/1212.1873#page=6) already suffice for all algebraic bases and outside a packing-dimension-zero set of bases. Indeed the family is analytic in $`1/\beta`$, and two distinct infinite codes give different power series, so there is no identically coincident pair. The exceptional set in that application can be taken simultaneously for all the countably many $`m,r`$. Its product with a bounded $`t`$-interval has packing dimension at most one, by taking countable upper-box covers of the exceptional bases and multiplying by an interval. Thus the newer dimension theorem is needed here only to include **every fixed transcendental base** in the sectional assertion, not for the joint bound or the assertion for every fixed $`t`$.

For each point of $`F_r`$, truncate at $`j=n-1`$ and put $`i=n-j`$. After scaling by $`t\beta^n`$ the remaining terms have indices not congruent to $`r`$. The removed infinite tail and the discarded indices $`i<N`$ together cost $`O_{\beta,t,N}(1)`$ in this scaled coordinate. Rounding the remaining terms costs at most $`n`$. Thus $`F_r`$ is covered by $`|S_{r,n}|`$ intervals of length $`O_{\beta,t,N}((n+1)\beta^{-n})`$. Its Hausdorff dimension forces $`\liminf n^{-1}\log|S_{r,n}|\ge\log\beta`$; otherwise these covers give zero Hausdorff measure at some exponent below one. The matching upper bound follows from the total sum, proving (2).

## 4. Fourier smoothing at step two

Suppose some tail $`i\ge N`$ of the $`b_i`$, taken late enough for positivity and distinctness, has no progression of length $`L\ge2`$ and step two among its subset sums. For each phase $`r`$ and each multiple $`n`$ of $`m`$, let $`\nu_{r,n}`$ be uniform on the **distinct integers** in $`S_{r,n}`$, and let $`\mu_{r,n}`$ be the law of the sum of the $`b_i`$ in $`D_{r,n}`$ independently chosen with probability $`1/2`$. Then $`p=\nu_{r,n}*\mu_{r,n}`$ is supported on subset sums of this tail. In particular

```math
\|p\|_2^2\gg_{\beta,t}\beta^{-n},\qquad
\|\nu_{r,n}\|_2^2=\beta^{-n}\exp(o(n)).
```

The first bound uses Cauchy–Schwarz and the length $`O_{\beta,t}(\beta^n)`$ of the entire ambient interval.

Every $`L`$ consecutive positions on a single parity class include a zero of $`p`$. Telescoping from each position to such a zero, applying Cauchy–Schwarz, then summing over the starting positions gives

```math
\|p\|_2^2\le L^2\|p(\cdot+2)-p\|_2^2 .
```

For $`\widehat p(\theta)=\sum_x p(x)e^{2\pi i x\theta}`$, the Fourier multiplier of this difference has modulus $`|e^{4\pi i\theta}-1|`$. Choose $`\eta=1/(16\pi L)`$, so off $`K_\eta`$ it is at most $`1/(4L)`$. Parseval and the preceding inequality show that

```math
\frac{\|p\|_2^2}{2L^2}
\le 4\int_{K_\eta}|\widehat p(\theta)|^2\,d\theta
\le 4\|\nu_{r,n}\|_2^2\max_{\theta\in K_\eta}|\widehat\mu_{r,n}(\theta)|^2 .
```

Consequently for each $`r`$ there is some $`\theta_r\in K_\eta`$ with

```math
\prod_{i\in D_{r,n}} |\cos(\pi b_i\theta_r)|
=|\widehat\mu_{r,n}(\theta_r)|\ge\exp(-o(n)).
```

Each index at which $`\|b_i\theta_r\|>\epsilon`$ costs a factor at most $`\cos(\pi\epsilon)<1`$. Summing the resulting $`o(n)`$ bad-index bounds over the fixed number of phases and including the discarded prefix proves (1) at all large multiples of $`m`$. The lemma therefore bounds the exceptional set for this $`N,L`$. Countably many rectangles, $`N,L`$ suffice.

## 5. Signed exact overlaps

There are only countably many remaining $`\beta`$. Fix one and a nonzero signed polynomial $`P(X)=\sum_{j=0}^h e_jX^j`$ with $`P(\beta)=0`$ and $`e_h\ne0`$. Then

```math
z_i=\sum_{j=0}^h e_j b_{i+j}=-\sum_{j=0}^h e_j\{t\beta^{i+j}\}
```

is a bounded integer sequence.

Two kinds of multipliers may be discarded, both countable for this $`\beta`$:

* If $`z_i`$ is eventually zero, the tail of $`b_i`$ is specified by a starting index and $`h`$ integers via the recurrence. It determines $`t=\lim b_i\beta^{-i}`$.
* If all sufficiently late $`b_i`$ are divisible by some $`q\ge3`$, then each successive $`b_i`$ is uniquely determined by $`b_{i-1}`$ and $`q`$ there. Indeed the next floor has at most three consecutive possibilities since $`\beta<2`$. Again there are only countably many possible tails.

Otherwise a fixed positive integer $`a=|z_i|`$ recurs infinitely often. For each such $`i`$ there are two subset sums on $`[i,i+h]`$ differing by $`a`$, by using the positive and negative coefficients of $`P`$. As many disjoint such blocks as desired are available past any cutoff.

In any given tail, let $`g`$ be the gcd of $`a`$ and the residue classes of $`b_i`$ modulo $`a`$ occurring infinitely often, using integer representatives. Then $`g\le2`$, since otherwise the tail eventually consists of multiples of $`g`$. A finite set of terms in that tail has subset sums representing all multiples of $`g`$ modulo $`a`$: take $`a`$ copies of each recurring class at distinct indices, since the nonnegative combinations generate the same subgroup as the integer combinations modulo $`a`$. Let $`C`$ bound the chosen representatives as ordinary nonnegative integers. Beyond these terms choose $`k`$ disjoint defect blocks. They give a progression $`B+aj`$, $`0\le j\le k`$. For any multiple $`y`$ of $`g`$ in $`[C,ka]`$, one of the chosen representatives $`w`$ has $`y\equiv w\bmod a`$, so $`B+y`$ is obtained by adding $`w`$ to this progression. As $`k`$ is arbitrary and $`g\in\{1,2\}`$, this gives arbitrarily long step-two progressions. This finishes the proof of the parity criterion.

## 6. The exceptional set for strong completeness itself

Outside $`E`$, failure of strong completeness means that $`a_n`$ is eventually always even. We include the details of a uniform porosity estimate, extending the fixed-base subdivision argument cited above to both sections and the plane.

Work on a compact rectangle in the original $`(\alpha,t)`$ variables. Fix $`N`$ and require $`a_n`$ even for all $`n\ge N`$. In a small interval of length $`\ell`$ on either section, or in a square of side $`\ell`$ jointly, let $`z`$ denote the varying parameter on a section and $`\alpha`$ in the square. For $`f_n=t\alpha^n`$, choose the first $`n\ge N`$ such that $`\ell\,\partial_z f_n\ge4`$ at the center. As $`\ell\to0`$, uniformly on the rectangle, $`n\to\infty`$ and $`n=O(\log(1/\ell))`$. The derivative ratio between successive indices tends uniformly to $`\alpha<\sqrt2`$, so the center quantity is at most $`6`$ for small $`\ell`$. On the whole interval or square the derivative changes by a factor $`1+o(1)`$, since $`n\ell=o(1)`$. Hence

```math
3.5\le\ell\,\partial_z f_n\le7 .
```

In a square the change in $`f_n`$ across its $`t`$-direction is $`o(1)`$ because $`\partial_t f_n/\partial_\alpha f_n=\alpha/(nt)`$.

At the central value of the other coordinate the image of the $`z`$-interval has length at least $`3.5`$, so contains a full cell $`[j,j+1]`$ with $`j`$ odd. The inverse image of $`[j+1/8,j+7/8]`$ has length at least $`3\ell/28>2\ell/32`$. It contains a closed member of the subdivision into 32 equal intervals; throughout that member, also across the whole other coordinate in a square, the floor is odd. At most 31 children survive on a section and at most $`31\cdot32`$ squares jointly. Iterating from sufficiently small boxes gives the claimed upper box bounds for fixed $`N`$ locally. Countable stability gives the packing bounds, including the exceptional set $`E`$ already estimated. $`\square`$
