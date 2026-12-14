> **ID:** `R189` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2016
> **Target / Source:** [Bennett, Dadush and Stephens-Davidowitz, §1.3, p. 5](https://arxiv.org/pdf/1605.03613v3#page=5)
> **Verification Status:** ⚙️ [Ancillary shear checks](checks/REPLAY.md) · No Lean verification
> **Supporting Proof:** [Polynomial conditioning by integer shears](SHEARS.md)
> **Scope & Prior-Work Credit:** Seysen (1993) gave the quasipolynomial bound. This proof proposes a polynomial existence bound for every Euclidean lattice. It does not claim an optimal exponent or an efficient algorithm.
> **Epistemic Status:** Proposed AI-assisted proof, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED (AI full read) · [report](../../../review/reports/r189.md)
> **Quantitative companion:** [For each fixed $`\epsilon>0`$, $`S(B)\le C_\epsilon n^{16+\epsilon}`$](SMALL-PEELS.md) · [separate review](../../../review/notes/r189-small-peels.md)

---

# Polynomial simultaneous reduction of a lattice and its dual

## Statement

Let $`n\ge1`$. All lattices are Euclidean and taken in their real spans. Write $`\langle\cdot,\cdot\rangle`$ for the Euclidean inner product, $`\|\cdot\|`$ for its norm and $`\det L`$ for the covolume of a lattice $`L`$ in its span. Its dual is $`L^*=\{y\in\operatorname{span}L:\langle y,x\rangle\in\mathbb Z\text{ for all }x\in L\}`$. For a basis $`B=(b_1,\ldots,b_n)`$ of a rank-$`n`$ lattice $`\Lambda`$, write $`B^*=(b_1^*,\ldots,b_n^*)`$ for its dual basis, so $`\langle b_i,b_j^*\rangle=\delta_{ij}`$. Put

```math
 S(B)=\max_i \|b_i\|\,\|b_i^*\|,\qquad S(\Lambda)=\inf_B S(B).
```

**Theorem.** There is an absolute constant $`C`$ such that every rank-$`n`$ Euclidean lattice has a basis with

```math
 \boxed{\qquad S(B)\le C n^{1441} .\qquad}
```

The claim is **existence of a polynomial bound**, not optimality of the exponent or an algorithmic running time. In particular the measure $`\sum_i\|b_i\|^2\|b_i^*\|^2`$ is also polynomially bounded for this basis: it lies between $`S(B)^2`$ and $`nS(B)^2`$.

## Prior work and what is new

[Seysen (1993)](https://doi.org/10.1007/BF01202355) proved $`S(\Lambda)\le n^{O(\log n)}`$. [Maze, §2](https://arxiv.org/pdf/0911.5049v3#page=2) made the constants in a quasipolynomial estimate explicit. [Bennett, Dadush and Stephens-Davidowitz, §1.3](https://arxiv.org/pdf/1605.03613v3#page=5) ask for the correct bound in their Theorem 1.3 and specifically raise the possibility of a polynomial bound for every lattice. The theorem here answers that possibility affirmatively, without settling the sharp growth rate.

We use the two parts of Seysen's reduction as presented in [Bennett, Dadush and Stephens-Davidowitz, §2.6.2](https://arxiv.org/pdf/1605.03613v3#page=10). The [shear lemma](SHEARS.md) controls a real upper unitriangular matrix and its inverse after a right multiplication by an integer upper unitriangular matrix. The new geometric step below gives a basis whose Gram–Schmidt lengths cannot decrease by more than a polynomial factor between any earlier and later index. The two estimates are combined directly in §5.

The key is to choose a long primitive vector at the front of the basis, then a matched long primitive dual vector at the back. The two operations restore the covolume without rescaling the residual lattice. One must control *both* ends of the lattice throughout. We keep two small Gaussian masses bounded while decreasing their radius by a factor $`\exp(-100/h)`$ in dimension $`h`$. Their total radius loss is polynomial. The projection estimate uses an exact integral counting all windings about the chosen vector, not only nearby multiples.

## 1. Gaussian notation

For a rank-$`h`$ lattice $`L`$ of covolume $`D`$ let

```math
 \theta_a(L-y)=\sum_{x\in L}e^{-\pi\|x-y\|^2/a^2},\qquad a>0.
```

By Gaussian Poisson summation, $`\theta_a(L-y)\le\theta_a(L)`$ and

```math
 \theta_a(L)=\frac{a^h}{D}\theta_{1/a}(L^*).
 \tag{1}
```

In particular $`\theta_a(L)/a^h`$ is nonincreasing. Differentiating this last fact yields

```math
 \sum_{x\in L}\|x\|^2e^{-\pi\|x\|^2/a^2}
 \le \frac{ha^2}{2\pi}\theta_a(L).
 \tag{2}
```

We will also need the following discrete log-convexity:

```math
 \theta_{\sqrt 2 a}(L)^2\le\theta_a(L)\theta_{2a}(L).
 \tag{3}
```

Indeed, in the product sum over $`x,y\in L`$ group by $`u=x+y`$ and complete squares. The result is
$`\sum_{u\in L}e^{-\pi\|u\|^2/(4a^2)}\theta_a(L-u/2)`$.
Use the maximum-at-zero bound.

Suppose for now that

```math
 h\ \text{is sufficiently large},\quad
 0<\sigma\le 1/h,\quad D\ge1/10,\qquad
 \theta_\sigma(L)\le2,\qquad\theta_\sigma(L^*)\le2.
 \tag{4}
```

There is no upper bound on $`D`$ in this hypothesis, except what follows from the masses. Both lattices have nonzero lengths at least $`\sigma\sqrt{\log 2/\pi}`$ by counting a vector and its negative. Thus for either $`J=L,L^*`$ and $`0<a\le\sigma`$,

```math
 \theta_a(J)\le 1+2^{1-(\sigma/a)^2},
 \tag{5}
```

by comparing each nonzero summand to the corresponding summand at $`\sigma`$.

Here is a useful bound on intermediate scales. Put $`M=\lceil4\log_2(1/\sigma)\rceil`$. For $`0\le j\le M`$,

```math
 \theta_{2^{j/2}\sigma}(L)\le20\,(2^{j/2})^{0.51 h}.
 \tag{6}
```

Indeed the logarithms form a convex sequence by (3). At $`j=0`$ the mass is at most two, and at $`j=M`$ it is at most $`20(2^{M/2}\sigma)^h`$ by (1) since $`2^{M/2}\sigma\ge1/\sigma`$. Interpolate these two bounds. The exponent of $`2^{j/2}`$ in the interpolated power is $`h(1-2\log_2(1/\sigma)/M)\le h(1/2+1/(2M))`$, at most $`0.51h`$ for all sufficiently large $`h`$, uniformly in $`\sigma`$.

## 2. One long primitive vector

Write $`\pi_v`$ for orthogonal projection onto the hyperplane perpendicular to a nonzero vector $`v`$. For $`v\in L`$, $`v\ne0`$, let $`k(v)=[L\cap\mathbb R v:\mathbb Z v]`$.

**Peeling lemma.** Under (4), choose any

```math
 \sigma^{-5}\le B\le\sigma^{-9},\qquad
 s=\sigma e^{-100/h},\qquad g=B\sqrt{h/(2\pi)} .
```

There exists a primitive $`v\in L`$ such that

```math
 g/2\le\|v\|\le2g,\qquad \theta_s(\pi_v L)<2 .
 \tag{7}
```

The dual of the projection is $`L^*\cap v^\perp`$; its mass at $`s`$ is automatically at most two.

### 2.1. The sampling law

Use the probability on nonzero $`v\in L`$ proportional to
$`e^{-\pi\|v\|^2/B^2}/\|v\|`$. Write $`W`$ for its normalizing sum and $`Z=\theta_B(L)`$. By (1) and $`\theta_{1/\sigma}(L)\ge1`$, we have $`D\le2\sigma^{-h}`$, so

```math
 Z\ge B^h/D\ge(B\sigma)^h/2 .
```

Jensen's inequality for $`x\mapsto x^{-1/2}`$ under the ordinary Gaussian conditioned on $`v\ne0`$, and (2), give

```math
 W\ge \frac{Z}{g}(1-1/Z)^{3/2}.
 \tag{8}
```

Under this law, the probability of missing the indicated shell is $`O(e^{-c h})`$ with an absolute $`c>0`$, uniformly in all parameters. For $`\|v\|>2g`$, compare the ordinary Gaussian to that at $`\sqrt2B`$. The mass is at most $`e^{-h}\theta_{\sqrt2 B}(L)\le e^{-h}2^{h/2}Z`$, before multiplying by $`1/\|v\|\le1/(2g)`$. For the lower tail group the vectors into shells $`g/2^{j+1}<\|v\|\le g/2^j`$, $`j\ge1`$. Whenever $`B/2^j\ge1/\sigma`$, the number of vectors in this shell is at most

```math
 e^{h/2}\theta_{B/2^j}(L)\le2e^{h/2}2^{-jh} Z
```

by (1) and (4). Multiply by $`2^{j+1}/g`$ and sum. All smaller vectors not yet counted have norm at most $`\sqrt{h/(2\pi)}/\sigma`$. Their total weight is at most

```math
 \frac{1}{\sigma\sqrt{\log2/\pi}}\,e^{h/2}\theta_{1/\sigma}(L)
 \ \le\ O(\sigma^{-1}) e^{h/2}(B\sigma)^{-h} Z.
```

After division by (8) this is exponentially small as well: $`g/\sigma=O(\sqrt h\,\sigma^{-10})`$ and $`B\sigma\ge\sigma^{-4}`$. This proves the shell bound.

### 2.2. All windings

For every nonzero $`v\in L`$ we have

```math
 k(v)\,\theta_s(\pi_v L)
 =\frac{\|v\|}{s}
    \int_{-1/2}^{1/2}\theta_s(L-\tau v)\,d\tau .
 \tag{9}
```

Indeed group by the projected lattice point. The longitudinal coordinates on its line run over a coset of $`(\|v\|/k(v))\mathbb Z`$. The integration traverses $`k(v)`$ full periods, so the longitudinal Gaussian contributes $`s k(v)/\|v\|`$.

Set

```math
 E(\tau)=\sum_{v,x\in L}
   \exp\left[-\pi\left(\frac{\|v\|^2}{B^2}
                  +\frac{\|x-\tau v\|^2}{s^2}\right)\right].
```

By (8) and (9), including $`v=0`$ only to increase the upper bound, the expected value of the left side of (9) is at most

```math
 \big(1+O(e^{-c h})\big)\sqrt{\frac{h}{2\pi}}\,
 \frac{B}{s}\int_{-1/2}^{1/2}\frac{E(\tau)}{Z}\,d\tau .
 \tag{10}
```

The constant $`c>0`$ may decrease in successive estimates.

For any relatively prime pair of integers $`(q,p)`$ put

```math
 X=\sqrt{q^2+(B/s)^2(p-\tau q)^2}.
```

We have

```math
 \frac{E(\tau)}{Z}
 \ \le\ \frac{\theta_{B/X}(L)}{Z}\,\theta_{sX}(L)
 \ \le\ X^{-h}\theta_{X/B}(L^*)\,\theta_{sX}(L).
 \tag{11}
```

To prove the first inequality complete $`(q,p)`$ to a unimodular two-by-two matrix with second column $`(q',p')`$, and write $`(v,x)=(q y+q'z,p y+p'z)`$. This is a bijection of $`L^2`$. The quadratic form in the exponent becomes

```math
 \frac{X^2}{B^2}\|y+\lambda z\|^2
       +\frac{1}{s^2 X^2}\|z\|^2
```

for some real $`\lambda`$, by completing the square and using the determinant. Sum first over $`y`$ with the translated Gaussian bound. The second inequality follows from (1).

### 2.3. Outside the central interval

On $`s/B<|\tau|\le1/2`$, take $`X`$ minimal over nonzero integral pairs (so a minimizing pair is primitive). Then

```math
 \sqrt2\le X\le\sqrt{2 B/s}.
```

The lower bound follows by considering $`q=0`$, $`|q|=1`$ and $`|q|\ge2`$. The upper bound follows by Minkowski's theorem on the square in the two-dimensional lattice of pairs $`(q,(B/s)(p-\tau q))`$, of determinant $`B/s`$. In particular $`X/B\le\sigma`$ for large $`h`$ and (4) bounds the dual factor in (11) by two.

If $`X\ge \sigma^{-2}`$, use

```math
 X^{-h}\theta_{sX}(L)
 \le X^{-h}\theta_{\sigma X}(L)
 \le 20\sigma^h
```

by (1) and (4). Its contribution to (10) is exponentially small since $`B/s\le 2\sigma^{-10}`$.

For $`1\le Y\le2\sigma^{-2}`$ the set of $`\tau\in[-1/2,1/2]`$ with minimal $`X\le Y`$ has measure $`O(Y^2 s/B)`$. Indeed $`q=0`$ is impossible. After changing sign take $`1\le q\le Y`$; each of $`O(q)`$ integers $`p`$ gives an interval of length at most $`2Ys/(qB)`$, since $`Ys/B<1`$. This measure estimate cancels the potentially large $`B/s`$ in (10).

By (1), $`X^{-h}\theta_{\sigma X}(L)`$ decreases weakly with $`X`$. Thus on $`[\sqrt2,2]`$ it is at most $`20(\sqrt2)^{-0.49 h}`$ by (6), and on $`[2^j,2^{j+1}]`$ for $`j\ge1`$ with $`2^j\le\sigma^{-2}`$ it is at most $`20(2^j)^{-0.49 h}`$ by the same estimate. Combining the measure bound with these bounds and summing a geometric series gives $`O(e^{-c h})`$ for the remaining contribution outside the central interval, uniformly even for arbitrarily small $`\sigma`$.

### 2.4. The central interval

For $`|\tau|\le s/B`$ take $`(q,p)=(1,0)`$ and let $`u=B\tau/s`$, $`y=1+u^2=X^2`$. By (5) the factor $`\theta_{X/B}(L^*)`$ in (11) is $`1+O(e^{-c h})`$ uniformly, since $`X\le\sqrt2`$, $`B\ge\sigma^{-5}`$ and $`\sigma\le1/h`$. Up to the same multiplicative error, the central contribution to (10) is bounded by

```math
 \sqrt{\frac{h}{2\pi}}\int_{-1}^1 y^{-h/2}
       \sum_{z\in L} e^{-a\,l_z/y}\,du,\qquad
 l_z=\pi\|z\|^2/\sigma^2,\quad a=e^{200/h}.
 \tag{12}
```

For $`l_z>0.4h`$, compare to $`\sum_z e^{-l_z/2}=\theta_{\sqrt2\sigma}(L)`$. The integrand without the leading square root, restricted to these terms, is at most

```math
 20\exp\left(h\left[-\tfrac12\log y-\frac{0.4}{y}
                          +0.2+0.255\log2\right]\right)
```

by (6) and $`a\ge1`$. For $`1\le y\le2`$ the bracket is decreasing and at $`y=1`$ is less than $`-0.02`$. Thus these terms cost only $`O(e^{-c h})`$.

For $`l_z\le0.4h`$ extend the integral in (12) to the real line term by term. The normalization satisfies

```math
 \sqrt{\frac{h}{2\pi}}\int_{\mathbb R}(1+u^2)^{-h/2}\,du
 =\sqrt{h/2}\frac{\Gamma((h-1)/2)}{\Gamma(h/2)}
 \le\sqrt{\frac h{h-2}},
```

by log-convexity of the gamma function. Under the normalized density proportional to $`(1+u^2)^{-h/2}`$, the random variable $`V=u^2/(1+u^2)`$ has the beta distribution with parameters $`1/2,(h-1)/2`$ by substitution. Its $`j`$-th moment is $`(1/2)_j/(h/2)_j`$ with rising factorials. Expanding the exponential and using $`(h/2)_j\ge(h/2)^j`$ gives

```math
 \mathbb E e^{a l_z V}\le (1-2a l_z/h)^{-1/2}\le e^{10 l_z/h}.
```

Indeed $`a\le1.05`$ for large $`h`$, so $`2a l_z/h\le0.84`$, and $`-\log(1-x)\le x/(1-x)`$. Since $`1/y=1-V`$, the normalized integral of $`e^{-a l_z/y}`$ is at most $`e^{-l_z-190l_z/h}`$, using $`a\ge1+200/h`$. For $`z\ne0`$ we have $`l_z\ge\log2`$. The sum of $`e^{-l_z}`$ over these nonzero vectors is at most one. Therefore (10) gives

```math
 \mathbb E\big[k(v)\theta_s(\pi_v L)\big]
 \le \sqrt{\frac h{h-2}}\big(1+2^{-190/h}\big)+O(e^{-c h})
 <2-\frac1h
```

for sufficiently large $`h`$, since $`190\log2>3`$.

As the sampled quantity is at least one, the probability it is strictly less than two is at least $`1/h`$. The shell failure probability is smaller. Hence there is a vector in the shell with $`k(v)=1`$ and $`\theta_s(\pi_v L)<2`$, proving the lemma. $`\square`$

## 3. Matched primal and dual steps

For now let $`L`$ have rank $`h\le n`$, determinant in $`[1/2,2]`$ and satisfy the two mass conditions of (4) at some $`\sigma\le1/h`$. We describe a recursive construction of its basis. Fix an absolute $`h_0\ge3`$ so large that all sufficiently-large-rank estimates of §2 and the scale inequalities below hold for $`h\ge h_0`$. When $`h\ge h_0+2`$ perform the following pair of steps.

**First step.** Use the lemma on $`L`$ with $`B=\sigma^{-7}`$, giving primitive $`v`$ of length $`a_v`$ and projection $`L'=\pi_v L`$ of rank $`h-1`$. Its determinant is $`D/a_v`$: extend the primitive vector to a basis and take the projected volume. At $`\sigma'=\sigma e^{-100/h}`$ we have $`\theta_{\sigma'}(L')\le2`$ by (7), and $`\theta_{\sigma'}((L')^*)\le2`$ because $`(L')^*=L^*\cap v^\perp`$.

**Second step.** Apply the lemma to $`(L')^*`$ at scale $`\sigma'`$ with

```math
 B'=\frac{a_v}{D}\sqrt{\frac{2\pi}{h-1}}.
```

This input satisfies the hypotheses. Its determinant $`a_v/D`$ is at least $`1/10`$ by the lower shell bound, although it need not be near one. Also $`\sigma'\le1/(h-1)`$ and

```math
 \tfrac14\sigma^{-7}\le B'\le 5\sigma^{-7},
 \qquad (\sigma')^{-5}\le B'\le(\sigma')^{-9}
```

for large $`h`$, since $`\sigma\le 1/h`$. The result is primitive $`w\in (L')^*`$ of length

```math
 a_w\in [a_v/(2D),\,2a_v/D].
```

Set $`L''=L'\cap w^\perp`$, of rank $`h-2`$, and $`\sigma''=\sigma'e^{-100/(h-1)}`$. The dual of $`L''`$ in its span is $`\pi_w((L')^*)`$, by the dual-of-projection identity and biduality. Consequently

```math
 \theta_{\sigma''}((L'')^*)\le2,\quad
 \theta_{\sigma''}(L'')\le2,\quad
 \det L''=D a_w/a_v\in[1/2,2].
```

The second mass bound follows by restriction from $`L'`$. The determinant equality follows from primitivity of $`w`$ in the dual: its values on $`L'`$ are all integers, surjectively, so the layer spacing perpendicular to the kernel is $`1/a_w`$. This proves the same invariant for the next pair of steps. **No dilation of the residual lattice is used.**

Given a basis of $`L''`$, append a point of $`L'`$ on which $`w`$ takes value one, obtaining a basis of $`L'`$. Lift that basis through $`\pi_v`$ and prepend $`v`$, obtaining a basis of $`L`$ since the kernel in $`L`$ is $`\mathbb Z v`$. The Gram–Schmidt lengths are $`a_v`$, then those of $`L''`$, then $`1/a_w`$. The large lengths of representatives before projection do not change this list.

For the bounded-rank stop $`1\le h\le h_0+1`$, the two mass bounds imply both first minima are at least $`c_0\sigma`$ for $`c_0=\sqrt{\log 2/\pi}`$. Choose successively shortest nonzero projected vectors, lifting each: a shortest vector is primitive, so these form a basis. Every projected suffix lattice $`P`$ of rank $`j`$ has $`P^*`$ a sublattice of $`L^*`$ and hence minimum at least $`c_0\sigma`$. Minkowski's theorem on a cube in the span gives $`\lambda_1(P)\le\sqrt j\,(\det P)^{1/j}`$, and the dual inequality gives $`(\det P)^{1/j}\le\sqrt j/(c_0\sigma)`$. Thus every Gram–Schmidt length is at most $`(h_0+1)/(c_0\sigma)`$. For the lower bound, two consecutive lengths $`a,b`$ obey $`b\ge\sqrt3\,a/2`$: lift a shortest vector of length $`b`$ in the next projection and reduce its component along the preceding shortest vector modulo $`a`$ to magnitude at most $`a/2`$. Its lifted length must be at least $`a`$. Starting with the first minimum gives a lower bound $`c_0(\sqrt3/2)^{h_0}\sigma`$ for every length. This also covers rank one. Empty residuals need no basis.

If the initial radius in this recursion is $`(n+1)^{-2}`$, the radii throughout are bounded below by

```math
 (n+1)^{-2}\exp\left(-100\sum_{j=1}^n1/j\right)
 \ge e^{-100}(n+1)^{-102}.
 \tag{13}
```

By the first shell bound $`a_v`$ is between constants times $`\sigma^{-7}\sqrt h`$; the matched $`a_w`$ is within an absolute factor of $`a_v`$. Hence all the lengths at these steps, and those at the bounded-rank stop, are in

```math
 [c_1 n^{-715}, C_1 n^{715}]
 \tag{14}
```

for absolute positive constants $`c_1,C_1`$. Indeed $`7\cdot102+1/2<715`$. The bound accounts for the **whole** recursion, not one polynomial factor per level.

## 4. Stable factors and the general lattice

We include the usual stable-factor filtration argument. In a nonzero Euclidean lattice choose a nonzero primitive sublattice $`J`$ minimizing

```math
 \alpha=(\det J)^{1/\operatorname{rank}J}.
```

Here primitive means the intersection of the lattice with the real span of $`J`$. A minimum exists: in each rank the nonzero exterior products of lattice bases lie in a discrete exterior-power lattice, and their norms are the covolumes. Saturating can only decrease covolume. Project the entire lattice orthogonally beyond $`J`$ and repeat on its quotient. The successive minima of normalized covolume $`\alpha_1,\alpha_2,\ldots`$ chosen in this procedure are nondecreasing: the preimage of a rank-$`l`$ sublattice of the quotient of covolume $`E`$ has rank $`l+\operatorname{rank}J`$ and covolume $`E\det J`$, so $`E\ge\alpha^l`$.

Each selected factor scaled by $`1/\alpha_i`$ has determinant one and every nonzero sublattice has covolume at least one in its own span. In particular the first minimum is at least one. So is the first minimum of its dual: for a primitive dual vector the kernel in the factor has covolume equal to the vector's length times the determinant, by the layer-spacing formula of §3. In rank one the statement is direct. For any such factor or its dual the Gaussian mass at $`\sigma_0=(n+1)^{-2}`$ is at most

```math
 1+\sum_{j=1}^\infty(2j+3)^n e^{-\pi j^2(n+1)^4}\le2
```

by packing disjoint balls of radius $`1/2`$ about vectors of length below $`j+1`$. The elementary final inequality follows, for example, from $`2j+3\le 5^j`$ for $`j\ge1`$.

Apply §3 separately to each scaled factor, with the **same** starting radius $`\sigma_0`$, to obtain (14). Restore each scale, then concatenate the bases in filtration order, lifting through the successive projections. This is a basis of $`\Lambda`$, since all the kernels are primitive. Its Gram–Schmidt lengths $`g_1,\ldots,g_n`$ are exactly the concatenated lists from (14) multiplied by their respective $`\alpha_i`$. Because these scales are nondecreasing, even if they differ by arbitrarily large factors,

```math
 \eta:=\max_{a\le b} g_a/g_b\ \le\ (C_1/c_1)n^{1430}.
 \tag{15}
```

No product of distortion bounds across factors appears.

## 5. Completing simultaneous reduction

Write the resulting basis matrix as $`O\,\operatorname{diag}(g_i)\,U`$ with $`O`$ orthogonal in orthonormal coordinates on the span, and $`U`$ upper unitriangular. By the [shear lemma](SHEARS.md), some integer upper unitriangular $`Z`$ makes $`W=UZ`$ and $`W^{-1}`$ have every entry bounded by $`2(n+1)^5`$ in absolute value. The basis after right multiplication by $`Z`$ is still a basis of $`\Lambda`$.

Its $`i`$-th column involves the lengths $`g_a`$ only for $`a\le i`$, and the corresponding column of the dual basis involves $`1/g_b`$ only for $`b\ge i`$. Therefore

```math
 \|b_i\|\,\|b_i^*\|
 \le 4n(n+1)^{10}\max_{a\le i\le b}g_a/g_b
 \le C n^{1441}
```

by (15). This proves the theorem. $`\square`$

## Sources and reproducibility

- M. Seysen, [*Simultaneous reduction of a lattice basis and its reciprocal basis*](https://doi.org/10.1007/BF01202355), Combinatorica 13 (1993), 363–376.
- G. Maze, [*Some Inequalities Related to the Seysen Measure of a Lattice*](https://arxiv.org/abs/0911.5049v3), §2.
- H. Bennett, D. Dadush and N. Stephens-Davidowitz, [*On the Lattice Distortion Problem*](https://arxiv.org/abs/1605.03613v3), [Theorem 1.3](https://arxiv.org/pdf/1605.03613v3#page=3), [§1.3](https://arxiv.org/pdf/1605.03613v3#page=5), and [Theorems 2.15–2.16](https://arxiv.org/pdf/1605.03613v3#page=11).
- O. Regev and N. Stephens-Davidowitz, [*A Reverse Minkowski Theorem*, §2.4](https://arxiv.org/pdf/1611.05979v6#page=12), for stable factors and the canonical filtration. Section 4 proves the properties used here directly; the reverse Minkowski bound is not an input.

The proof uses no computation. The [replay instructions](checks/REPLAY.md) and [script](checks/verify.py) concern only finite rational examples of the [shear lemma](SHEARS.md). They do not test the Gaussian projection argument.
