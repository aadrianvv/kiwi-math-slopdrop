# The sharp finite density for equal products of distinct factors

*Research draft; not externally reviewed.*

Let $M(N)$ be the largest size of a set $A\subseteq\{1,\ldots,N\}$ such that for any two **subsets** $S,T\subseteq A$,
$$
\prod_{a\in S}a=\prod_{a\in T}a\quad\Longrightarrow\quad |S|=|T|.
$$
Factors cannot repeat within a product. Forbidding common factors across the two products is equivalent by cancellation; requiring nonempty subsets does not affect the asymptotic since one can discard $1$.

**Theorem.** With
$$
d=2\log(1+\sqrt e)-1-4\int_1^{\sqrt e}\frac{\log t}{t+1}\,dt
=0.656999\ldots,\qquad \alpha=(1+d)/2,
$$
one has
$$
\boxed{M(N)=(\alpha+o(1))N.}
$$
In fact the upper bound holds under just the parity condition $|S|\equiv |T|\pmod 2$ for equal products.

**Scope and provenance.** The finite extremum is already discussed in [P. Erdős, *Extremal Problems in Number Theory* (1965), p. 182, (4)](https://users.renyi.hu/~p_erdos/1965-02.pdf#page=2), where the convention on repeated indices is not explicit. The [1980 survey of Erdős, p. 114](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=26) explicitly uses subsets, reports Ruzsa's negative answers to what is now [problem 786](https://www.erdosproblems.com/786), and leaves the optimal finite deficit $c$ undetermined. The value determined here is the asymptotic one, $c=1-\alpha=0.171500\ldots$; no finite-$N$ inequality with the precise endpoint constant is asserted.

[S. Li, *A negative answer to Erdős Problem #786*, Theorems 1–2 and the following paragraph](https://arxiv.org/pdf/2609.37471#page=2) gives an upper harmonic bound $\frac12\log N+(\log\log N+2)^2$ for $N\ge286$, an absolute finite deficit $\eta=e^{-5000}$ for $N\ge\exp(200000)$, and conjectures the sharp asymptotic above, with computations through $N=60$. The matching construction and the connection with real multiplicative means are due to [T. Tao, discussion of #786](https://www.erdosproblems.com/forum/thread/786), as credited by Li. The proof here does not use either of Li's two bounds. [Localized relations on aiXiv](https://aixiv.online/abs/2612.00818) address deletion robustness, not the sharp finite density. We make no claim to a first negative answer or to a new lower construction. The strict upper density $1/e$ for a *single infinite set*, reported in the survey and treated in [a separate reconstruction](https://github.com/Asaka-Astronage/erdos-934-786) (publication archive, `erdos-786/PROOF.md`), is a different question; the [supplementary examples](https://github.com/Asaka-Astronage/erdos-934-786/blob/main/density-separation/RESULT_codex_b.md) concern separation of densities and finite truncations.

As Li notes, even $\{2,3,4\}$ satisfies the distinct-subset condition while $2\cdot2=4$. The obstacle to using a sign-valued multiplicative function directly is that the distinct-subset condition need not supply any exact linear weight for the individual primes. We first obtain an approximate **complex** phase certificate by an integral identity on the prime torus. A concentration theorem for such phases then yields the real extremal constant. In particular we do not assume that exponentiating a rational additive function by $\pi i$ gives a real sign.

## 1. Subset-product entropy and a phase certificate

Discard all members of $A$ having a prime divisor exceeding $Y=N/(\log N)^{30}$. The loss is $o(N)$ by $\sum_{Y<p\le N}N/p=o(N)$ from Mertens. Call the remainder $B$. For $b\in B$, let $v_b=(v_p(b))_{p\le Y}$ be its prime-exponent vector. The number of distinct subset sums of these vectors is at most
$$
D=\prod_{p\le Y}(1+v_p(N!)),\qquad \log D\ll N/(\log N)^{29},
$$
since $B$ has no repeated integer and every $v_p(N!)\le N$.

Let $(z_p)_{p\le Y}$ be independent Haar-uniform points of the unit circle, and write $z^{v_b}=\prod_p z_p^{v_p(b)}$. Orthogonality gives
$$
\int\prod_{b\in B}|1-z^{v_b}|^2\,dz
=\int\prod_{b\in B}|1+z^{v_b}|^2\,dz
\ge 4^{|B|}/D .
$$
Indeed, the second integral counts ordered pairs of subsets with equal product, which gives the lower bound by Cauchy–Schwarz. In the first integral the same pairs have coefficient $(-1)^{|S|+|T|}=1$ by the parity hypothesis. Consequently some choice of $z$ satisfies
$$
D^{-1}\le\prod_{b\in B}\left(1-\tfrac14|1+z^{v_b}|^2\right)
\le \exp\left(-\tfrac14\sum_{b\in B}|1+z^{v_b}|^2\right).
$$
Extending the chosen prime values completely multiplicatively, and assigning $1$ at the discarded primes, gives a unit-circle-valued $f$ satisfying
$$
|1+f(b)|\le (\log N)^{-6}
$$
for all but $o(N)$ members of $A$: there are at most $4(\log N)^{12}\log D\ll N/(\log N)^{17}$ exceptions in $B$.

We prove the following separate concentration estimate, uniform in the completely multiplicative circle-valued function, which is allowed to vary with $N$:
$$
\#\{m\le N: |1+f(m)|\le(\log N)^{-6}\}
\le (\alpha+o(1))N. \tag{1}
$$
The width matters: without accuracy beyond $1/\log N$ one must contend with phases such as $m^{i\pi/\log N}$.

## 2. Bounded reciprocal mass of the active primes

Suppose (1) fails along a sequence, with the displayed set containing at least $(\alpha+4\epsilon)N$ integers for some fixed $\epsilon>0$. Put $H=\lfloor(\log N)^4\rfloor$. For $1\le j\le H$ the mean of $f^j$ has absolute value at least $d+8\epsilon-o(1)$, by multiplying by $(-1)^j$, taking real parts on the displayed set and using $|f(m)^j-(-1)^j|\le j|1+f(m)|$ there.

For circle-valued prime functions write
$$
\mathbb D(g,h)^2=\sum_{p\le N}\frac{1-\Re(g(p)\overline{h(p)})}{p}.
$$
This is the square of a weighted Euclidean distance; in particular $\mathbb D$ satisfies the triangle inequality and is invariant under multiplication by the same phase. Write $n^{it}$ for the function $m\mapsto m^{it}$.

The large-mean consequence of Halász's theorem supplies $t_j$ with
$$
|t_j|\ll 1,\qquad \mathbb D(f^j,n^{it_j})\ll 1 \tag{2}
$$
uniformly in $j$. For clarity, [Granville, Harper and Soundararajan, *A new proof of Halász's Theorem, and its consequences*, Corollary 1.2](https://arxiv.org/pdf/1706.03749#page=2) applies with $\kappa=1$ since our functions are completely multiplicative of modulus one. With $s=1+1/\log N$ the corollary gives $|F_j(s+it_j)/(s+it_j)|\gg\log N$ for the Dirichlet series of $f^j$. The bound $|F_j(s+it_j)|\le\zeta(s)\ll\log N$ bounds $t_j$, and taking log absolute values in the Euler products gives (2) as $p^{-s}\ge e^{-1}/p$ for $p\le N$.

For bounded real $u$, $\mathbb D(n^{iu},1)\ll1$ implies $|u|\ll1/\log N$. Indeed the corresponding sum with weights $p^{-s}$ over all primes is still bounded, since $\sum_{p>N}p^{-s}\ll1$ by partial summation and Chebyshev. Thus $|\zeta(s+iu)|\gg\log N$ by Euler products, forcing the assertion by the simple pole at one. Applying this observation and the triangle inequality to (2) gives
$$
|t_{a+b}-t_a-t_b|\ll1/\log N\qquad(a,b\ge1,\ a+b\le H).
$$
Take $q=\lfloor H/j\rfloor$ and iterate to obtain $q t_j=t_{qj}+O(q/\log N)$. It follows that $|t_j|\ll1/\log N$ for $1\le j\le J=\lfloor H/\log N\rfloor$. Hence $\mathbb D(f^j,1)\ll1$ for these $j$, using $\sum_{p\le N}(\log p)^2/p\ll(\log N)^2$.

Call a prime $p\le N$ active when $|1-f(p)|\ge4/J$. For $|z|=1$ and $|1-z|\ge4/J$ one has $|\sum_{j=1}^J z^j|\le J/2$. Averaging the squared distances just obtained therefore gives
$$
\sum_{p\ {\rm active}}\frac1p\ll1. \tag{3}
$$
Replace $f(p)$ by $1$ at inactive primes to get $f_0$. This changes any value up to $N$ by at most $4\log_2 N/J=o(1)$, by complete multiplicativity.

## 3. Rounding finitely many labels

We pass to a subsequence and construct completely multiplicative functions $g=g_N$ with values in a **fixed** group of $2^r$-th roots of unity, $r\ge1$, for which
$$
\#\{m\le N:g(m)=-1\}\ge(\alpha+2\epsilon)N . \tag{4}
$$
This avoids any hypothesis about the subgroup generated by the original, unrounded phases.

Form the measures $\mu_N=\sum_{p\ {\rm active}}p^{-1}\delta_{f(p)}$ on the circle. Their masses are bounded by (3), so along a subsequence they converge weakly to a finite measure $\mu$. The mean number of active prime factors of $m\le N$, counted with multiplicity, is at most $\sum_{p\ {\rm active}}1/(p-1)\ll1$. Choose a fixed $K$ so the fraction with more than $K$ such factors is less than $\epsilon$.

For $1\le j\le K$ let $E_j$ be the closed set of $j$-tuples of phases whose product is $-1$. Restricted to $E_j$, the measure $\mu^{\otimes j}$ is supported in the measure-theoretic sense on tuples of atoms of $\mu$: fixing the other coordinates determines the remaining one uniquely, so the part with a nonatomic coordinate has measure zero by Fubini. Choose a finite set $P$ of atoms such that
$$
\sum_{j=1}^K\mu^{\otimes j}(E_j\setminus P^j)<\epsilon/2 .
$$
Choose pairwise disjoint open neighborhoods of the points of $P$, with union $U$, small enough that any tuple of at most $K$ points of $U$ whose product is sufficiently close to $-1$ has rounded product **exactly** $-1$ when each point is replaced by its neighborhood center. This follows by separation of the finitely many possible center products from $-1$ whenever they are unequal to it.

Let $\eta_N=(\log N)^{-6}+4\log_2 N/J\to0$. The fraction of integers having exactly $j$ active factors, product of their phases within $\eta_N$ of $-1$, and at least one such phase outside $U$, is at most
$$
\mu_N^{\otimes j}\{(z_1,\ldots,z_j)\notin U^j:\ |1+z_1\cdots z_j|\le\eta_N\}.
$$
Indeed, for each ordered prime tuple the fraction of integers divisible by its product is at most the product of the reciprocals, including for repeated primes. The limsup is at most $\mu^{\otimes j}(E_j\setminus U^j)$, by weak convergence of the product measures on the compact space, first replacing $\eta_N$ by a fixed positive tolerance and then decreasing it to zero. Summing over $j\le K$ loses less than $\epsilon$ for large $N$. Integers with no active factors have $f_0(m)=1$.

Round the active prime labels in $U$ to their centers and all other prime labels to $1$. The preceding estimates give exact product $-1$ on at least $(\alpha+2\epsilon)N$ integers. The subgroup of the circle generated by $P$ and $-1$ is finitely generated abelian; its torsion subgroup is finite cyclic and contains the unique element of order two, $-1$. Project along a free complement onto the $2$-primary part of the torsion subgroup, preserving $-1$. Composing the rounded function with this homomorphism gives (4).

## 4. A real large-mean bound

We need the following consequence of [Granville and Soundararajan, *The spectrum of multiplicative functions*, Ann. of Math. 153 (2001), 407–470](https://annals.math.princeton.edu/2001/153-2/p04), abbreviated GS. We specify the steps with the [preprint numbering](https://arxiv.org/pdf/math/9909190).

**Lemma.** For any fixed $\Delta>0$, if $h:\mathbb N\to\{\pm1\}$ is completely multiplicative and $N^{-1}\sum_{m\le N} h(m)\ge d+\Delta$, then for all sufficiently large $N$,
$$
\lambda:=\sum_{\substack{p\le N\\h(p)=-1}}\frac1p <1/3 .
$$

Write $y=\exp((\log N)^{2/3})$, $u=\log N/\log y$ and split $\lambda=\lambda_0+\lambda_1$ at $y$, with the first piece for $p\le y$. The deduction of Corollary 1 after [GS Theorem 5.1](https://arxiv.org/pdf/math/9909190#page=29) gives uniformly
$$
\frac1N\sum_{m\le N}h(m)=
\prod_{\substack{p\le y\\h(p)=-1}}\frac{p-1}{p+1}\cdot\sigma(u)+o(1).
$$
Here $\sigma$ is their real integral-equation solution for the prime averages $\chi(t)=\vartheta(y^t)^{-1}\sum_{p\le y^t}h_1(p)\log p$, with $h_1(p)=1$ for $p\le y$ and $h_1(p)=h(p)$ otherwise, $\vartheta(v)=\sum_{p\le v}\log p$, and $\chi=1$ before $t=1$. Put
$$
I=\int_0^u(1-\chi(t))\,\frac{dt}{t}=2\lambda_1+o(1).
$$
For the last equality, change variables to $v=y^t$ and interchange the sum and integral: a negative prime $y<p\le N$ contributes $2\log p\int_p^N dv/(v\log v\,\vartheta(v))$. By the prime number theorem with $\vartheta(v)=v+O(v/\log v)$ this equals $2/p+O(1/(p\log p)+\log p/(N\log N))$, with total error $o(1)$.

If $I\ge1$, GS Theorem 5.1 gives $|\sigma(u)|\le d$ (their $\delta_1=-d$), which is impossible here. For $0\le I\le1$, GS Proposition 3.6 gives
$$
\sigma(u)\le 1-I+\tfrac12 I^2\le 2^{-I}.
$$
Indeed their second inclusion-exclusion integral is at most $I^2$ by dropping the simplex restriction, and $\log(1-I+I^2/2)$ is convex on $[0,1]$, so it lies below the chord. The Euler factor product is at most $\exp(-2\lambda_0)$, thus
$$
d+\Delta\le 2^{-2\lambda}+o(1).
$$
Since $d>2^{-2/3}$ this proves the lemma. For an elementary check on this strict comparison, $t+1\ge2\sqrt t$ gives $d\ge 2\log(1+\sqrt e)-9+6e^{1/4}>0.64>2^{-2/3}$.

## 5. Descending through the roots of unity

Let $\mathcal U_j$ denote the $2^j$-th roots of unity ($\mathcal U_1=\{1,-1\}$). For the **unchanged** $g$ of (4), define
$$
\mathcal B_j=\{p\le N:g(p)\notin\mathcal U_j\},\qquad
\lambda_j=\sum_{p\in\mathcal B_j}1/p,\qquad
Z_j(m)=\sum_{p\in\mathcal B_j}v_p(m).
$$
For $m$ uniform up to $N$ we have, for all $j$,
$$
\Pr(Z_j=1)\ge\lambda_j-\lambda_j^2-\pi(N)/N,\qquad
\Pr(Z_j\ge2)\le\lambda_j^2. \tag{5}
$$
For the first inequality start with $\sum_{p\in\mathcal B_j}\lfloor N/p\rfloor/N$, and for each $p$ subtract the probabilities of $pq\mid m$ for all $q\in\mathcal B_j$, including $q=p$. The second is the union bound over the same products. Whenever $j\ge1$ and $Z_j=1$ the product $g(m)$ lies outside $\mathcal U_j$, so it cannot be $-1$.

We show $\lambda_j<1/3$ by downward induction from $\lambda_r=0$ to $j=1$. Suppose this holds at some $j\ge2$. Form a **real** completely multiplicative sign $h$ by taking
$$
h(p)=g(p)^{2^{j-1}}\quad (p\le N,\ p\notin\mathcal B_j)
$$
and independent fair signs at the primes of $\mathcal B_j$; set $h(p)=1$ above $N$. The other prime labels have been powered into signs **before** randomizing the exceptional primes. Thus:

* On $Z_j=0$, $g(m)=-1$ implies $h(m)=+1$.
* On $Z_j=1$, the original target $-1$ was impossible, but $h(m)=+1$ with probability $1/2$.
* On $Z_j\ge2$, allow the loss of every original target.

By (5) some choice of signs therefore satisfies
$$
\Pr(h(m)=1)\ \ge\ \Pr(g(m)=-1)
+\tfrac12\lambda_j(1-3\lambda_j)-\pi(N)/(2N)
\ \ge\ \alpha+2\epsilon-o(1).
$$
Its mean exceeds $d+\epsilon$ for large $N$. Every prime of $\mathcal B_{j-1}\setminus\mathcal B_j$ has sign $-1$ under $h$, so Section 4 gives $\lambda_{j-1}-\lambda_j<1/3$. Consequently $\lambda_{j-1}<2/3$. If it were at least $1/3$, (5) would give
$$
\Pr(g(m)\ne-1)\ \ge\ \Pr(Z_{j-1}=1)\ \ge\ 2/9-o(1)>1-\alpha,
$$
contradicting (4). This proves the induction.

**Boundary levels and the rounding trap.** At $j=2$ this step gives $h(p)=+1$ for $g(p)=\pm1$ and $h(p)=-1$ for $g(p)=\pm i$; all labels of order at least eight are randomized at once. The result is used only to bound $\lambda_1$, not as a substitute for $g$ in the next step. For example, with $g(p)=e^{i\pi/4}$ and $g(q)=i$, simply replacing $g(p)$ by a fair sign would leave $pq$ with value $\pm i$, gaining no target even though $Z_2(pq)=1$. Squaring $g(q)$ first eliminates this obstruction. If $r=1$, the induction is empty and $\mathcal B_1$ is empty.

Finally, at $j=1$, leave $g(p)$ unchanged on primes up to $N$ outside $\mathcal B_1$ and independently choose fair signs on $\mathcal B_1$. All other labels up to $N$ are now already real. On $Z_1=0$ every target is retained; on $Z_1=1$ the new value is a fair sign and the original value was not $-1$; on $Z_1\ge2$ lose at most the entire class. Hence some real completely multiplicative sign $h$ has
$$
\Pr(h(m)=-1)\ge\Pr(g(m)=-1)+\tfrac12\lambda_1(1-3\lambda_1)-\pi(N)/(2N)\ge\alpha+2\epsilon-o(1).
$$
This contradicts [GS Corollary 1](https://arxiv.org/pdf/math/9909190#page=3), which bounds that fraction by $\alpha+o(1)$. This proves (1).

## 6. Sharpness

Take all integers up to $N$ having exactly one prime factor (counted with multiplicity) exceeding $N^{1/(1+\sqrt e)}$. Their specified prime-factor count is completely additive and equals one, so even equal products with repetitions must have equal lengths. There can be at most two such factors in an integer up to $N$, since $3/(1+\sqrt e)>1$. Hence the set is exactly the negative set of the completely multiplicative sign that is negative on these large primes and positive on all smaller ones. By the extremizing example (1.2) and Corollary 1 of GS its size is $(\alpha+o(1))N$. A possible endpoint prime changes the count by $o(N)$. This proves the theorem.

