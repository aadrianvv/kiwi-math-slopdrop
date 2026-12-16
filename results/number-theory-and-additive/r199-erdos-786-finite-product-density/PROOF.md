# Equal products of distinct factors: sharp finite density and stability

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r199.md)
>
> The report distinguishes an author-side AI reread from independent review. The full ranked statement is now [formalized in Lean](../../../formalization/R199-LEAN-SCOPE.md). This is not external peer review.

## Statement

Write $`[N]=\{1,\ldots,N\}`$ and $`\Pi(S)=\prod_{a\in S}a`$, with $`\Pi(\varnothing)=1`$. For $`A\subseteq[N]`$ consider two conditions on all $`S,T\subseteq A`$:

* **Equal length:** $`\Pi(S)=\Pi(T)`$ implies $`|S|=|T|`$.
* **Equal parity:** $`\Pi(S)=\Pi(T)`$ implies $`|S|\equiv |T|\pmod 2`$.

Factors cannot repeat **within** a product. Requiring disjoint subsets is equivalent by cancellation. If one requires nonempty subsets, removing $`1`$ recovers the conventions above at a cost of at most one element.

Let $`M(N)`$ and $`M_2(N)`$ be the largest sizes under equal length and equal parity respectively. Define

```math
d=2\log(1+\sqrt e)-1-4\int_1^{\sqrt e}\frac{\log t}{t+1}\,dt,
\qquad \alpha=\frac{1+d}{2}=0.8284995\ldots,
```

and write $`v_p(n)`$ for the exponent of $`p`$ in $`n`$. The comparison set is

```math
E_N=\left\{n\in[N]:\ \sum_{p>N^{1/(1+\sqrt e)}}v_p(n)=1\right\}.
```

**Theorem.** As $`N\to\infty`$,

```math
|E_N|\le M(N)\le M_2(N)\le(\alpha+o(1))N,
\qquad |E_N|=(\alpha+o(1))N.
```

Moreover, for every $`\varepsilon>0`$ there are $`\delta>0`$ and $`N_0`$ such that for all $`N\ge N_0`$ and every $`A\subseteq[N]`$ satisfying equal parity,

```math
|A|\ge(\alpha-\delta)N\quad\Longrightarrow\quad
|A\triangle E_N|\le\varepsilon N .
```

Here $`\triangle`$ denotes symmetric difference. The sharp **asymptotic** deficit for the equal-length condition is thus $`1-\alpha=0.17150049\ldots`$. There is no assertion of a finite-$`N`$ inequality with the exact endpoint constant or of literal uniqueness at finite $`N`$.

## Prior work and what is new

The finite extremum occurs in [Erdős (1965), p. 182, (4)](https://users.renyi.hu/~p_erdos/1965-02.pdf#page=2), without an explicit convention on repeated indices. There Erdős credits Selfridge with the earlier prime-block construction of density approaching $`1/e`$. [Erdős (1980), p. 114](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=26) explicitly uses subsets, reports Ruzsa's negative answers to both qualitative questions now listed as [Erdős #786](https://www.erdosproblems.com/786), and leaves the optimal finite deficit undetermined.

**Known lower bound.** [Tao's discussion of #786](https://www.erdosproblems.com/forum/thread/786) gives $`E_N`$ and its limiting proportion. This is the negative set of the Hall–Montgomery sign from [Granville–Soundararajan, (1.2) and Corollary 1](https://arxiv.org/pdf/math/9909190#page=3). The same example occurs in [Tao, *On product representations of squares*, p. 2](https://arxiv.org/pdf/2405.11610#page=2) and [Fleiner, Juhász, Kövér, Pach and Sándor, *Product representation of perfect cubes*, Theorem 9 of the preprint](https://arxiv.org/pdf/2405.12088#page=4), for the related perfect-power problems.

**Earlier upper bounds.** [Li, *A negative answer to Erdős Problem #786*, Theorems 1–2 and following paragraph](https://arxiv.org/pdf/2609.37471#page=2) proves a harmonic bound and a finite deficit $`\eta=e^{-5000}`$ for $`N\ge\exp(200000)`$ under equal length. Li conjectures the asymptotic above for distinct factors, following Tao. The proof here uses neither of Li's bounds. The $`1/e`$ bound for the upper density of a *single infinite set*, reported in the survey and treated in a [separate reconstruction](https://github.com/Asaka-Astronage/erdos-934-786), concerns a different quantity.

**Contribution.** We prove the matching upper bound for subsets, even assuming only equal parity (§§1–5), and stability in symmetric difference (§§7–9). The lower bound (§6), the candidate constant and the qualitative negative answers are not claimed as new.

In particular, equal parity does **not** supply the exact real sign used for sets in which no odd number of distinct elements has square product. Indeed, a violation of equal parity would leave an odd-size subset with square product after cancellation, but the converse fails. Tao explains the equivalence between the square-product restriction and an exact sign on p. 2 of the paper above. For that class he records both the sharp bound and, in footnote 4 crediting Granville, the stability consequence of Granville–Soundararajan. The step here is to reach those conclusions **without** an exact sign. [Tao's post 4061](https://www.erdosproblems.com/forum/thread/786#post-4061) discusses the variant allowing repetitions. Repeated factors cannot be used in the subset problem: Li's example $`\{2,3,4\}`$ satisfies the equal-length condition, but $`2\cdot 2=4`$, and every completely multiplicative real sign $`h`$ has $`h(4)=h(2)^2=1`$. Nor can one assume that exponentiating a rational additive weight by $`\pi i`$ gives a real sign. We instead obtain an approximate **complex** phase certificate by integrating over the prime torus, then prove a uniform concentration bound that recovers the real extremal constant.

## 1. Subset-product entropy and a phase certificate

Let $`A`$ satisfy equal parity. Discard all members of $`A`$ having a prime divisor exceeding $`Y=N/(\log N)^{30}`$. The loss is $`o(N)`$ by $`\sum_{Y<p\le N}N/p=o(N)`$ from Mertens. Throughout, logs are natural unless a base is indicated; $`\log_2 N=\log N/\log 2`$. Call the remainder $`B`$. For $`b\in B`$, let $`v_b=(v_p(b))_{p\le Y}`$ be its prime-exponent vector. The number of distinct subset sums of these vectors is at most

```math
D=\prod_{p\le Y}(1+v_p(N!)),\qquad \log D\ll N/(\log N)^{29},
```

since $`B`$ has no repeated integer and every $`v_p(N!)\le N`$.

Let $`(z_p)_{p\le Y}`$ be independent Haar-uniform points of the unit circle, and write $`z^{v_b}=\prod_p z_p^{v_p(b)}`$. Orthogonality gives

```math
\int\prod_{b\in B}|1-z^{v_b}|^2\,dz
=\int\prod_{b\in B}|1+z^{v_b}|^2\,dz
\ge 4^{|B|}/D .
```

Indeed, the second integral counts ordered pairs of subsets with equal product, which gives the lower bound by Cauchy–Schwarz. In the first integral the same pairs have coefficient $`(-1)^{|S|+|T|}=1`$ by the parity hypothesis. Consequently some choice of $`z`$ satisfies

```math
D^{-1}\le\prod_{b\in B}\left(1-\tfrac14|1+z^{v_b}|^2\right)
\le \exp\left(-\tfrac14\sum_{b\in B}|1+z^{v_b}|^2\right).
```

Extending the chosen prime values completely multiplicatively, and assigning $`1`$ at the discarded primes, gives a unit-circle-valued $`f`$ satisfying

```math
|1+f(b)|\le (\log N)^{-6}
```

for all but $`o(N)`$ members of $`A`$: there are at most $`4(\log N)^{12}\log D\ll N/(\log N)^{17}`$ exceptions in $`B`$.

We prove the following separate concentration estimate, uniform in the completely multiplicative circle-valued function, which is allowed to vary with $`N`$:

```math
\#\{m\le N: |1+f(m)|\le(\log N)^{-6}\}
\le (\alpha+o(1))N. \qquad\text{(1)}
```

The width matters: without accuracy beyond $`1/\log N`$ one must contend with phases such as $`m^{i\pi/\log N}`$.

## 2. Bounded reciprocal mass of the active primes

Suppose (1) fails along a sequence, with the displayed set containing at least $`(\alpha+4\epsilon)N`$ integers for some fixed $`\epsilon>0`$. Put $`H=\lfloor(\log N)^4\rfloor`$. For $`1\le j\le H`$ the mean of $`f^j`$ has absolute value at least $`d+8\epsilon-o(1)`$, by multiplying by $`(-1)^j`$, taking real parts on the displayed set and using $`|f(m)^j-(-1)^j|\le j|1+f(m)|`$ there.

For circle-valued prime functions write

```math
\mathbb D(g,h)^2=\sum_{p\le N}\frac{1-\Re(g(p)\overline{h(p)})}{p}.
```

This is the square of a weighted Euclidean distance; in particular $`\mathbb D`$ satisfies the triangle inequality and is invariant under multiplication by the same phase. Write $`n^{it}`$ for the function $`m\mapsto m^{it}`$.

The large-mean consequence of Halász's theorem supplies $`t_j`$ with

```math
|t_j|\ll 1,\qquad \mathbb D(f^j,n^{it_j})\ll 1 \qquad\text{(2)}
```

uniformly in $`j`$. For clarity, [Granville, Harper and Soundararajan, *A new proof of Halász's Theorem, and its consequences*, Corollary 1.2](https://arxiv.org/pdf/1706.03749#page=2) applies with $`\kappa=1`$ since our functions are completely multiplicative of modulus one. Indeed, the logarithmic-derivative coefficients at $`p^a`$ have modulus $`\log p`$. With $`s=1+1/\log N`$ a mean bounded away from zero forces their parameter $`M`$ to be bounded, so the corollary gives $`|F_j(s+it_j)/(s+it_j)|\gg\log N`$ for the Dirichlet series of $`f^j`$. The bound $`|F_j(s+it_j)|\le\zeta(s)\ll\log N`$ bounds $`t_j`$, and taking log absolute values in the Euler products gives (2) as $`p^{-s}\ge e^{-1}/p`$ for $`p\le N`$.

For bounded real $`u`$, $`\mathbb D(n^{iu},1)\ll1`$ implies $`|u|\ll1/\log N`$. Indeed the corresponding sum with weights $`p^{-s}`$ over all primes is still bounded, since $`\sum_{p>N}p^{-s}\ll1`$ by partial summation and Chebyshev. Thus $`|\zeta(s+iu)|\gg\log N`$ by Euler products, forcing the assertion by the simple pole at one. Applying this observation and the triangle inequality to (2) gives

```math
|t_{a+b}-t_a-t_b|\ll1/\log N\qquad(a,b\ge1,\ a+b\le H).
```

Take $`q=\lfloor H/j\rfloor`$ and iterate to obtain $`q t_j=t_{qj}+O(q/\log N)`$. It follows that $`|t_j|\ll1/\log N`$ for $`1\le j\le J=\lfloor H/\log N\rfloor`$. Hence $`\mathbb D(f^j,1)\ll1`$ for these $`j`$, using $`\sum_{p\le N}(\log p)^2/p\ll(\log N)^2`$.

Call a prime $`p\le N`$ active when $`|1-f(p)|\ge4/J`$. For $`|z|=1`$ and $`|1-z|\ge4/J`$ one has $`|\sum_{j=1}^J z^j|\le J/2`$. Averaging the squared distances just obtained therefore gives

```math
\sum_{p\ {\rm active}}\frac1p\ll1. \qquad\text{(3)}
```

Replace $`f(p)`$ by $`1`$ at inactive primes to get $`f_0`$. This changes any value up to $`N`$ by at most $`4\log_2 N/J=o(1)`$, by complete multiplicativity.

## 3. Rounding finitely many labels

We pass to a subsequence and construct completely multiplicative functions $`g=g_N`$ with values in a **fixed** group of $`2^r`$-th roots of unity, $`r\ge1`$, for which

```math
\#\{m\le N:g(m)=-1\}\ge(\alpha+2\epsilon)N . \qquad\text{(4)}
```

This avoids any hypothesis about the subgroup generated by the original, unrounded phases.

Form the measures $`\mu_N=\sum_{p\ {\rm active}}p^{-1}\delta_{f(p)}`$ on the circle. Their masses are bounded by (3), so along a subsequence they converge weakly to a finite measure $`\mu`$. The mean number of active prime factors of $`m\le N`$, counted with multiplicity, is at most $`\sum_{p\ {\rm active}}1/(p-1)\ll1`$. Choose a fixed $`K`$ so the fraction with more than $`K`$ such factors is less than $`\epsilon`$.

For $`1\le j\le K`$ let $`\mathcal L_j`$ be the closed set of $`j`$-tuples of phases whose product is $`-1`$. Restricted to $`\mathcal L_j`$, the measure $`\mu^{\otimes j}`$ is supported in the measure-theoretic sense on tuples of atoms of $`\mu`$: fixing the other coordinates determines the remaining one uniquely, so the part with a nonatomic coordinate has measure zero by Fubini. Choose a finite set $`P`$ of atoms such that

```math
\sum_{j=1}^K\mu^{\otimes j}(\mathcal L_j\setminus P^j)<\epsilon/2 .
```

Choose pairwise disjoint open neighborhoods of the points of $`P`$, with union $`U`$, small enough that any tuple of at most $`K`$ points of $`U`$ whose product is sufficiently close to $`-1`$ has rounded product **exactly** $`-1`$ when each point is replaced by its neighborhood center. This follows by separation of the finitely many possible center products from $`-1`$ whenever they are unequal to it.

Let $`\eta_N=(\log N)^{-6}+4\log_2 N/J\to0`$. The fraction of integers having exactly $`j`$ active factors, product of their phases within $`\eta_N`$ of $`-1`$, and at least one such phase outside $`U`$, is at most

```math
\mu_N^{\otimes j}\{(z_1,\ldots,z_j)\notin U^j:\ |1+z_1\cdots z_j|\le\eta_N\}.
```

Indeed, for each ordered prime tuple the fraction of integers divisible by its product is at most the product of the reciprocals, including for repeated primes. The limsup is at most $`\mu^{\otimes j}(\mathcal L_j\setminus U^j)`$, by weak convergence of the product measures on the compact space, first replacing $`\eta_N`$ by a fixed positive tolerance and then decreasing it to zero. Summing over $`j\le K`$ loses less than $`\epsilon`$ for large $`N`$. Integers with no active factors have $`f_0(m)=1`$.

Round the active prime labels in $`U`$ to their centers and all other prime labels to $`1`$. The preceding estimates give exact product $`-1`$ on at least $`(\alpha+2\epsilon)N`$ integers. The subgroup of the circle generated by $`P`$ and $`-1`$ is finitely generated abelian; its torsion subgroup is finite cyclic and contains the unique element of order two, $`-1`$. Project along a free complement onto the $`2`$-primary part of the torsion subgroup, preserving $`-1`$. Composing the rounded function with this homomorphism gives (4).

## 4. A real large-mean bound

We need the following consequence of [Granville and Soundararajan, *The spectrum of multiplicative functions*, Ann. of Math. 153 (2001), 407–470](https://annals.math.princeton.edu/2001/153-2/p04), abbreviated GS. We specify the steps with the [preprint numbering](https://arxiv.org/pdf/math/9909190).

**Lemma.** For any fixed $`\Delta>0`$, if $`h:\mathbb N\to\{\pm1\}`$ is completely multiplicative and $`N^{-1}\sum_{m\le N} h(m)\ge d+\Delta`$, then for all sufficiently large $`N`$,

```math
\lambda:=\sum_{\substack{p\le N\\h(p)=-1}}\frac1p <1/3 .
```

Write $`y=\exp((\log N)^{2/3})`$, $`u=\log N/\log y`$ and split $`\lambda=\lambda_0+\lambda_1`$ at $`y`$, with the first piece for $`p\le y`$. The deduction of Corollary 1 after [GS Theorem 5.1](https://arxiv.org/pdf/math/9909190#page=29) gives uniformly

```math
\frac1N\sum_{m\le N}h(m)=
\prod_{\substack{p\le y\\h(p)=-1}}\frac{p-1}{p+1}\cdot\sigma(u)+o(1).
```

Here $`\sigma`$ is their real integral-equation solution for the prime averages $`\chi(t)=\vartheta(y^t)^{-1}\sum_{p\le y^t}h_1(p)\log p`$, with $`h_1(p)=1`$ for $`p\le y`$ and $`h_1(p)=h(p)`$ otherwise, $`\vartheta(v)=\sum_{p\le v}\log p`$, and $`\chi=1`$ for $`0\le t\le1`$ (also where $`\vartheta(y^t)=0`$). Their solution satisfies $`\sigma(u)=1`$ on $`[0,1]`$ and $`u\sigma(u)=\int_0^u\sigma(u-t)\chi(t)\,dt`$. Put

```math
I=\int_0^u(1-\chi(t))\,\frac{dt}{t}=2\lambda_1+o(1).
```

For the last equality, change variables to $`v=y^t`$ and interchange the sum and integral: a negative prime $`y<p\le N`$ contributes $`2\log p\int_p^N dv/(v\log v\,\vartheta(v))`$. By the prime number theorem with $`\vartheta(v)=v+O(v/\log v)`$ this equals $`2/p+O(1/(p\log p)+\log p/(N\log N))`$, with total error $`o(1)`$.

If $`I\ge1`$, the running integral reaches one at some point no later than $`u`$, so GS Theorem 5.1 gives $`|\sigma(u)|\le d`$ (their $`\delta_1=-d`$), which is impossible here. For $`0\le I\le1`$, [GS Proposition 3.6](https://arxiv.org/pdf/math/9909190#page=21) gives

```math
\sigma(u)\le 1-I+\tfrac12 I^2\le 2^{-I}.
```

Indeed their second inclusion-exclusion integral is at most $`I^2`$ by dropping the simplex restriction, and $`\log(1-I+I^2/2)`$ is convex on $`[0,1]`$, so it lies below the chord. The Euler factor product is at most $`\exp(-2\lambda_0)`$, thus

```math
d+\Delta\le 2^{-2\lambda}+o(1).
```

Since $`d>2^{-2/3}`$ this proves the lemma. For an elementary check on this strict comparison, $`t+1\ge2\sqrt t`$ gives $`d\ge 2\log(1+\sqrt e)-9+6e^{1/4}>0.64>2^{-2/3}`$. Indeed $`e^{1/4}>1.284`$ by the first five terms of its series. With $`q=\sqrt e/(2+\sqrt e)>0.451`$, one has $`\log(1+\sqrt e)>2(q+q^3/3+q^5/5)>0.97`$.

## 5. Descending through the roots of unity

Let $`\mathcal U_j`$ denote the $`2^j`$-th roots of unity ($`\mathcal U_1=\{1,-1\}`$). For the **unchanged** $`g`$ of (4), define

```math
\mathcal B_j=\{p\le N:g(p)\notin\mathcal U_j\},\qquad
\lambda_j=\sum_{p\in\mathcal B_j}1/p,\qquad
Z_j(m)=\sum_{p\in\mathcal B_j}v_p(m).
```

For $`m`$ uniform up to $`N`$ we have, for all $`1\le j\le r`$,

```math
\Pr(Z_j=1)\ge\lambda_j-\lambda_j^2-\pi(N)/N,\qquad
\Pr(Z_j\ge2)\le\lambda_j^2. \qquad\text{(5)}
```

For the first inequality start with $`\sum_{p\in\mathcal B_j}\lfloor N/p\rfloor/N`$, and for each $`p`$ subtract the probabilities of $`pq\mid m`$ for all $`q\in\mathcal B_j`$, including $`q=p`$. The second is the union bound over the same products. Whenever $`j\ge1`$ and $`Z_j=1`$ the product $`g(m)`$ lies outside $`\mathcal U_j`$, so it cannot be $`-1`$.

We show $`\lambda_j<1/3`$ by downward induction from $`\lambda_r=0`$ to $`j=1`$. Suppose this holds at some $`j\ge2`$. Form a **real** completely multiplicative sign $`h`$ by taking

```math
h(p)=g(p)^{2^{j-1}}\quad (p\le N,\ p\notin\mathcal B_j)
```

and independent fair signs at the primes of $`\mathcal B_j`$; set $`h(p)=1`$ above $`N`$. The other prime labels have been powered into signs **before** randomizing the exceptional primes. Thus:

* On $`Z_j=0`$, $`g(m)=-1`$ implies $`h(m)=+1`$.
* On $`Z_j=1`$, the original target $`-1`$ was impossible, but $`h(m)=+1`$ with probability $`1/2`$.
* On $`Z_j\ge2`$, allow the loss of every original target.

By (5) some choice of signs therefore satisfies

```math
\Pr(h(m)=1)\ \ge\ \Pr(g(m)=-1)
+\tfrac12\lambda_j(1-3\lambda_j)-\pi(N)/(2N)
\ \ge\ \alpha+2\epsilon-o(1).
```

Its mean exceeds $`d+\epsilon`$ for large $`N`$. Every prime of $`\mathcal B_{j-1}\setminus\mathcal B_j`$ has sign $`-1`$ under $`h`$, so Section 4 gives $`\lambda_{j-1}-\lambda_j<1/3`$. Consequently $`\lambda_{j-1}<2/3`$. If it were at least $`1/3`$, (5) would give

```math
\Pr(g(m)\ne-1)\ \ge\ \Pr(Z_{j-1}=1)\ \ge\ 2/9-o(1)>1-\alpha,
```

contradicting (4). This proves the induction.

**Boundary levels and the rounding trap.** At $`j=2`$ this step gives $`h(p)=+1`$ for $`g(p)=\pm1`$ and $`h(p)=-1`$ for $`g(p)=\pm i`$; all labels of order at least eight are randomized at once. The result is used only to bound $`\lambda_1`$, not as a substitute for $`g`$ in the next step. For example, with $`g(p)=e^{i\pi/4}`$ and $`g(q)=i`$, simply replacing $`g(p)`$ by a fair sign would leave $`pq`$ with value $`\pm i`$, gaining no target even though $`Z_2(pq)=1`$. Squaring $`g(q)`$ first eliminates this obstruction. If $`r=1`$, the induction is empty and $`\mathcal B_1`$ is empty.

Finally, at $`j=1`$, leave $`g(p)`$ unchanged on primes up to $`N`$ outside $`\mathcal B_1`$ and independently choose fair signs on $`\mathcal B_1`$. All other labels up to $`N`$ are now already real. On $`Z_1=0`$ every target is retained; on $`Z_1=1`$ the new value is a fair sign and the original value was not $`-1`$; on $`Z_1\ge2`$ lose at most the entire class. Hence some real completely multiplicative sign $`h`$ has

```math
\Pr(h(m)=-1)\ge\Pr(g(m)=-1)+\tfrac12\lambda_1(1-3\lambda_1)-\pi(N)/(2N)\ge\alpha+2\epsilon-o(1).
```

This contradicts [GS Corollary 1](https://arxiv.org/pdf/math/9909190#page=3), which bounds that fraction by $`\alpha+o(1)`$. This proves (1), and applying (1) to the function from §1 gives the claimed upper bound for $`M_2(N)`$.

## 6. Sharpness: the known construction

Tao’s set $`E_N`$ consists of all integers up to $`N`$ having exactly one prime factor (counted with multiplicity) exceeding $`N^{1/(1+\sqrt e)}`$. Their specified prime-factor count is completely additive and equals one, so even equal products with repetitions must have equal lengths. There can be at most two such factors in an integer up to $`N`$, since $`3/(1+\sqrt e)>1`$. Hence the set is exactly the negative set of the completely multiplicative sign that is negative on these large primes and positive on all smaller ones. By the extremizing example (1.2) and Corollary 1 of GS its size is $`(\alpha+o(1))N`$. A possible endpoint prime changes the count by $`o(N)`$. This establishes the extremal asymptotic. It remains to show stability.

## 7. Uniform avoidance with bounded reciprocal mass

For each fixed $`C\ge1`$ there is $`\kappa(C)>0`$ such that, for every sufficiently large $`N`$ and every set $`\mathcal S`$ of primes $`\le N`$ with $`\sum_{p\in\mathcal S}1/p\le C`$, at least $`\kappa(C)N`$ integers $`m\le N`$ avoid every prime in $`\mathcal S`$.

Write $`\rho=e^{-2C}`$. Choose an odd integer $`K`$ so that $`\sum_{k>K} C^k/k!<\rho/8`$, a fixed integer $`U> \max(16,4K)`$, and an integer $`L>8C/\rho`$. For one of $`b=U^{-i}`$, $`0\le i<L`$, the primes of $`\mathcal S`$ in $`(N^{b/U},N^b]`$ have reciprocal sum $`<\rho/8`$, since these bands are disjoint.

For any $`N^{b/2}\le T\le N^b`$, the fraction, with denominator $`T`$, of positive integers up to $`T`$ avoiding $`\mathcal S`$ is at least $`\rho/2`$. Indeed, first consider $`\mathcal S_0=\mathcal S\cap[1,N^{b/U}]`$. The odd Bonferroni truncation at order $`K`$ (including order $`0`$) bounds its avoidance fraction below by

```math
\prod_{p\in\mathcal S_0}(1-1/p)-\sum_{k>K}\frac{C^k}{k!}
-O_K\left(N^{bK/U}/T\right) .
```

The last term accounts for all floors, including order zero. The product is at least $`\rho`$, since $`\log(1-1/p)\ge-2/p`$. The error is $`o(1)`$ uniformly, as $`K/U<1/4`$ and $`b`$ belongs to a fixed finite set. Primes of $`\mathcal S`$ in $`(N^{b/U},N^b]`$ cost at most $`\rho/8`$ by the union bound, and no larger ones can divide an integer up to $`T`$.

To apply this with a large total weight of residual ranges, take primes outside $`\mathcal S`$ with $`\log p/\log N\in (b/8,b/4]`$. They have reciprocal mass at least $`1/2`$ by Mertens's theorem and the band bound. Partition the exponent interval into $`\lceil 13/b\rceil\le14/b`$ equal half-open intervals. Their lengths are at most $`b^2/100`$. Some interval $`(t,t+w]`$ carries unmarked reciprocal mass at least $`b/28`$; write $`\mathcal P`$ for these unmarked primes. Set

```math
k=\left\lceil\frac{1-7b/8}{t}\right\rceil,\qquad 1\le k\le 8/b .
```

For each ordered $`k`$-tuple of $`\mathcal P`$, allowing repetitions, put $`D_0=p_1\cdots p_k`$. Since $`1-7b/8\le kt\le1-5b/8`$ and $`kw\le 0.08b`$, one has $`N^{b/2}\le N/D_0\le N^b`$. At least $`\rho N/(2D_0)`$ integers $`m\le N/D_0`$ avoid $`\mathcal S`$, and then so does $`D_0m`$. Summing gives at least

```math
\frac{\rho N}{2}\left(\frac b{28}\right)^k
```

such representations. Each $`n\le N`$ has at most $`8/b`$ prime factors $`>N^{b/8}`$ counted with multiplicity, so it has at most $`(8/b)^k`$ of these representations, since the tuple determines $`m`$. The minimum of $`\frac\rho2(b^2/224)^k`$ over the stated finite ranges of $`b,k`$ gives a positive $`\kappa(C)`$ independent of all later rounding choices.

## 8. Passing to nearly exact labels

Suppose there is a sequence $`N\to\infty`$ of sets $`A\subseteq[N]`$ satisfying equal parity with $`|A|\ge(\alpha-o(1))N`$ and $`|A\triangle E_N|>\varepsilon N`$ for some fixed $`\varepsilon>0`$.

By §1 we find completely multiplicative phases $`f=f_N`$ with $`|1+f(m)|\le(\log N)^{-6}`$ on all but $`o(N)`$ members of $`A`$. In §2 the means of $`f^j`$ for $`j\le H`$ now have absolute value at least $`d-o(1)`$, hence at least $`d/2`$ eventually. That section gives a constant $`C\ge1`$ bounding the reciprocal mass of all active primes; this $`C`$ depends only on the fixed positive mean threshold $`d/2`$.

Along a subsequence the active measures converge weakly. For each fixed $`\eta>0`$, precisely the rounding in §3 gives, for all sufficiently large $`N`$ of the subsequence, completely multiplicative labels $`g`$ in $`\mathcal U_r`$ for some finite $`r\ge1`$ such that

```math
\#\{m\in A:g(m)\ne-1\}\le\eta N,
\qquad \{p\le N:g(p)\ne1\}\subseteq\{\text{active primes}\}.
```

Indeed the losses there are absolute counts, so the argument preserves the actual points of $`A`$ apart from those losses, not just the size of the target fiber. One may use $`\eta/4`$ in place of the two truncation tolerances there and absorb the $`o(N)`$ initial loss. Taking $`\eta=1/\ell`$ successively and selecting one sufficiently large index for each $`\ell`$, we have these conclusions with loss $`o(N)`$ along a further subsequence. The orders $`2^r`$ can now vary, but $`C`$ is unchanged. In particular with $`m`$ uniform up to $`N`$, §7 gives the second inequality below, independently of the loss tolerances and of $`r`$:

```math
\Pr(g(m)=-1)\ge\alpha-o(1),\qquad
\Pr(\text{all prime factors of }m\text{ have label }1)\ge\kappa(C).
```

## 9. Descending and identifying the extremizer

Use the notation $`\mathcal B_j,\lambda_j,Z_j`$ of §5 and its estimates (5). For $`j\ge2`$ with $`\lambda_j<1/3`$, the same randomized real sign satisfies for some choice

```math
\Pr(h(m)=1)\ge
\Pr(g(m)=-1)+\kappa(C)
+\tfrac12\lambda_j(1-3\lambda_j)-\frac{\pi(N)}{2N}.
```

The additional term consists of integers avoiding the nonidentity primes. They lie in $`Z_j=0`$, have $`g(m)=+1`$, and contribute to $`h(m)=+1`$ for every choice. Thus the real mean exceeds $`d+\kappa(C)`$ eventually. The real large-mean lemma of §4 still gives $`\lambda_{j-1}-\lambda_j<1/3`$. As before, (5) rules out $`\lambda_{j-1}\in[1/3,2/3]`$, since $`2/9>1-\alpha`$. Descending from $`\lambda_r=0`$ gives $`\lambda_1<1/3`$. No errors accumulate with $`r`$: every estimate concerns the original $`g`$, and the threshold for $`N`$ is independent of $`j,r`$.

In fact $`\lambda_1<1/4`$ eventually, since otherwise (5) gives $`\Pr(g(m)\ne-1)\ge3/16-o(1)>1-\alpha`$. At $`j=1`$ the final randomization in §5 therefore supplies a real completely multiplicative sign $`h`$ with

```math
\Pr(h(m)=-1)\ge \Pr(g(m)=-1)+\lambda_1/8-\pi(N)/(2N).
```

By [Granville–Soundararajan, Corollary 1](https://arxiv.org/pdf/math/9909190#page=3), the left side is at most $`\alpha+o(1)`$. Hence $`\lambda_1=o(1)`$ and the mean of $`h`$ is $`-d+o(1)`$. The sign $`h`$ agrees with $`g`$ on all but $`o(N)`$ integers up to $`N`$, by the union bound for $`\mathcal B_1`$.

The equality characterization of the same corollary gives

```math
\sum_{\substack{p\le N\\h(p)\ne h_*(p)}}\frac1p=o(1),
\qquad h_*(p)=
\begin{cases}
1,&p\le N^{1/(1+\sqrt e)},\\
-1,&p>N^{1/(1+\sqrt e)} .
\end{cases}
```

An endpoint prime contributes $`o(1)`$. The union bound again implies that $`h`$ and the completely multiplicative extension of $`h_*`$ agree on all but $`o(N)`$ integers. Its negative set is exactly $`E_N`$ by §6. Therefore $`|A\setminus E_N|=o(N)`$, and $`|E_N|=(\alpha+o(1))N`$ with $`|A|\ge(\alpha-o(1))N`$ gives $`|A\triangle E_N|=o(N)`$. This contradicts the choice of sequence and proves stability. $`\square`$

## Reproducibility

The proof uses no computational assumption or numerical certificate. The displayed decimal expansions are for orientation; the inequalities use the integral formula and elementary bounds.
