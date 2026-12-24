# Strict log-concavity across the entire seaweed index range for large sizes

**Research draft, 12 December 2026.** This note combines the [low-index analysis](../r182-seaweed-tails/PROOF.md) and [high-index analysis](../r182-seaweed-tails/HIGH.md) with a bound on diagrams without common cuts. Together they give the following asymptotic version of [Lu, Conjecture 5.5](https://arxiv.org/abs/2610.25547v1). The conjecture asks for weak log-concavity for every size. We do not bound or check all exceptional small sizes.

**Theorem.** For all sufficiently large $n$, simultaneously for every $1<k<n$,

$$
a_{n,k}^2>a_{n,k-1}a_{n,k+1}.
$$

Here $a_{n,k}$ counts ordered pairs of compositions of $n$ whose block reversals have product with $k$ cycles. This is the index convention of the [companion](../r182-seaweed-tails/PROOF.md). The new step is to prove that diagrams without common cuts are exponentially rare for **every** fixed positive weight per cycle.

## 1. Growth rates

Let $A_n(y)=\sum_k a_{n,k} y^k$ for $y>0$, with $A_0=1$, and let $B_n(y)$ be the sum restricted to diagrams without a common internal cut. Use $B(x,y)=\sum_{n\ge1}B_n(y)x^n$. Decomposition into a sequence at common cuts gives

$$
\sum_{n\ge0} A_n(y)x^n=\frac{1}{1-B(x,y)}.
$$

Concatenation is injective for given lengths and adds indices. Thus $A_n$ is supermultiplicative and $g(y)=\lim A_n(y)^{1/n}$ exists, is finite, and satisfies $A_n(y)\le g(y)^n$. We first give strict lower bounds on $g$.

* For $0<y\le1/3$, the single-path count from the [cyclic avoidance theorem](../../results/enumerative-combinatorics/r117-cyclic-pattern-avoidance/PROOF.md) gives $g(y)\ge\lambda^2>1.322^2$. The weight $y$ on one path does not change the rate.
* For $1/3\le y\le1$, we have $g(y)>2$. A single path cannot have a common internal cut. The [first five path counts](../../results/enumerative-combinatorics/r117-cyclic-pattern-avoidance/checks/replay.py) are $1,2,6,14,34$, so their contribution to $B(1/2,y)$ is $59y/16>1$. Concatenating just these paths suffices.
* For $y\ge1$, $g(y)>2y$. Indeed every pair of equal single blocks of size $j$ contributes $(xy)^j$ to $B$ and the two different rows of size 2 contribute an additional $2x^2y$. At $x=1/(2y)$ this lower series exceeds 1, so a finite truncation already reaches 1 at a smaller positive argument. Concatenating just these terms proves the strict bound.

## 2. A gap for diagrams without common cuts

Fix $y>0$. Define

$$
h(y)=
\begin{cases}
(\sqrt y+\sqrt{y+8})/2,&0<y\le1,\\
2y,&y>1.
\end{cases}
$$

Then $h(y)<g(y)$ by Section 1. For the smallest range use $h(1/3)=\sqrt3<1.322^2$. When $y\le1$, the sum of weights $(\sqrt y)^{\#\text{ odd blocks}}$ on **one** row of length $s$ is at most $h(y)^s$. Its generating function including the empty row is $(1-x^2)/(1-\sqrt y\,x-2x^2)$, giving the bound by induction.

Call a block long if its length exceeds a fixed integer $L$. Let $u$ count vertices lying in short blocks in both rows. For $0<\delta<1$ we first bound all diagrams with $u\le\delta n$. Specify the long intervals in each row by a set of starts and a set of ends. There are at most
$$
\left(\sum_{i\le n/(L+1)}\binom ni\right)^4
\le \exp(4n H(1/(L+1)))
$$
possibilities, where $H(p)=-p\log p-(1-p)\log(1-p)$ is binary entropy in natural units. The complementary runs in the two rows have total length at most $n+u$. Allow arbitrary compositions on each run. For $y\le1$, since the total number of odd blocks is twice the number of paths, $y^I$ is at most the product of the one-row weights over the runs. For $y>1$ simply use $y^I\le y^n$ and count at most $2^{n+u}$ choices. In either case the weighted sum is bounded by

$$
\exp(4n H(1/(L+1))) h(y)^{(1+\delta)n}.
$$

Choose $\delta$ small and then $L$ large to make its exponential rate strictly below $g(y)$.

Consider now diagrams without common cuts with $u>\delta n$. At each of at least $m=\lfloor\delta n\rfloor-1$ internal positions immediately after such a vertex, we may impose a common cut. Choose any $t\le m$ of these positions and insert all missing cuts. Changing the reflection within a block of length at most $L$ changes the cycle count of the product by at most $L$, since a permutation supported there is a product of at most $L$ transpositions. This bound holds successively since the blocks only shrink. Thus the resulting weight is at least $c^t$ times the original, where $c=\min(y,1/y)^{2L}>0$.

The image has exactly the chosen common cuts. Each such position had at most three original states, so its full preimage multiplicity, including the choice of positions, is at most $3^t$. Summing over $t$ (the images for different $t$ are disjoint), the total original weight of this class times $(1+c/3)^m$ is at most $A_n(y)$. This proves
$$
\limsup B_n(y)^{1/n}<g(y) \qquad(0<y<\infty). \tag{1}
$$

## 3. Analyticity and curvature

Fix $y>0$ and write $R=1/g(y)$. By (1), $B$ is analytic in a neighborhood of the closed polydisk of radii $R,y$, since increasing the weight by a factor $1+\eta$ costs at most $(1+\eta)^n$. The sequence identity implies $B(R,y)=1$. Indeed the value cannot exceed 1 by convergence for $0<x<R$, and a smaller value gives convergence beyond $R$. At $|x|\le R, |z|=y$, the only solution to $B(x,z)=1$ is $(R,y)$. Equality in the triangle inequality forces all monomials to have phase zero, in particular those of bidegrees $(1,1)$ and $(2,1)$.

Since $B_x(R,y)>0$, the simple root $R(z)$ is analytic locally and agrees with $1/g(z)$ on nearby positive reals by monotonicity and the sequence identity. Write $p(v)=\log g(e^v)$ for real $v$. Give each individual diagram without common cuts, of size $N$ and index $I$, probability $e^{vI-p(v)N}$. Differentiating the sum of probabilities twice gives
$$
p'(v)=\frac{\mathbb E I}{\mathbb E N},\qquad
p''(v)=\frac{\mathbb E(I-p'(v)N)^2}{\mathbb E N}>0.
$$
The strict sign follows from the same two bidegrees. All moments exist by (1). The derivative increases from 0 to 1, since $p$ is bounded as $v\to-\infty$ and $p(v)-v$ is bounded as $v\to+\infty$ by Section 1 and the trivial upper bound $4\max(1,y)$ for $g$.

## 4. Interior coefficients

Take $t=k/n$ in any compact subinterval of $(0,1)$, and choose $v=v(t)$ by $p'(v)=t$. The possible $v$ range over a compact interval. Uniformly for small $|\theta|$,
$$
A_n(e^{v+i\theta})=W(v+i\theta)e^{np(v+i\theta)}
+O(e^{np(v)}\eta^n),\qquad
W(v)=\frac{1}{R B_x(R,e^v)},\quad 0<\eta<1 .
$$
This follows by subtracting the simple pole in $x$ and using Cauchy's estimate on a slightly larger circle. For the remaining angles up to $\pi$ in absolute value, only the error bound is needed and it holds by the absence of a denominator zero on $|x|\le R$. Both enlargements are uniform by compactness, (1), and the root uniqueness in Section 3.

Cauchy extraction on the circle of radius $e^v$ now gives
$$
a_{n,k}=\frac{e^{n(p(v)-tv)}W(v)}{\sqrt{2\pi n p''(v)}}
\left(1+\frac{E(t)}n+O(n^{-3/2})\right)
$$
with $E$ real analytic on the interval. Indeed the normalized phase $p(v+i\theta)-p(v)-it\theta$ has quadratic term $-p''(v)\theta^2/2$ uniformly bounded away from degeneracy. Apply the Taylor expansion and Gaussian integration in [Section 3](../r182-seaweed-tails/PROOF.md#3-uniform-coefficient-estimate) with large parameter $n$, this phase and amplitude $W(v+i\theta)$. The real part is at most $-c\theta^2$ locally and all other angles have already been bounded.

The second derivative of $p(v(t))-tv(t)$ is $-1/p''(v(t))$, strictly negative and bounded away from zero. The centered second difference in $k$ of $\log a_{n,k}$ is thus at most $-c'/n+O(n^{-3/2})$ for some $c'>0$, using a slightly larger compact interval for the neighbors. This proves strict log-concavity throughout the interior. Choose the compact interval to overlap both the [low-index](../r182-seaweed-tails/PROOF.md) and [high-index](../r182-seaweed-tails/HIGH.md) ranges. This proves the theorem.
