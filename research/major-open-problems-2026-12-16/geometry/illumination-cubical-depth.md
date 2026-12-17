# Antipodal illumination from coordinate cubes of linear depth

Let $K\subset\mathbb R^n$ be a full-dimensional unconditional convex body: it is compact, convex, and invariant under arbitrary coordinate sign changes. Normalize its coordinate intercepts to one by diagonal scaling. Thus $K\subseteq[-1,1]^n$ and $e_i\in K$. Write $k$ for any integer such that
$$
 \mathbf 1_I\in K\qquad (I\subseteq[n],\ |I|\le k).
 \tag{1}
$$
This means that $K$ contains every coordinate unit cube of dimension $k$ (with the other coordinates zero).

Write $H_2(p)=-p\log_2p-(1-p)\log_2(1-p)$ and let
$$
 c_* = H_2^{-1}\big(\log_2(3/2)\big)=0.14027650\ldots
$$
on the increasing branch.

**Theorem.** Suppose $n\ge3$ and $K\ne[-1,1]^n$. In either of the following regimes, $K$ can be illuminated by at most $2^{n-1}-1$ pairs of opposite directions.

* $k\ge n/2$, in every dimension in question.
* $k\ge cn$, for any fixed $c>c_*$ and every sufficiently large $n$ depending only on $c$.

In the second assertion one can use the following finite sufficient conditions for $3\le k<n/2$:
$$
 2^{k-2}\ge n,\qquad
 2^{\,n[H_2((k-2)/n)-\log_2(3/2)]}
       >16(n+1)^3 n\ln 3.
 \tag{2}
$$

In particular both the strict illumination bound $2^n-2$ and the strict X-ray bound $2^{n-1}-1$ hold in these regimes. A direction pair supplies a single X-ray line direction. The normalized cube itself requires $2^n$ directions by its disjoint open inward orthants at the vertices, and these suffice.

## 1. Normal tests, mistakes, and Hamming errors

Use response vectors $y$, so the illuminating motion is $x-ty$ for some $t>0$. It suffices to illuminate the extreme points: each boundary point is a finite convex combination of extreme points, and a motion of one term into the interior works for the convex combination after scaling the motion by its positive coefficient. Every extreme point has support $S$ of size at least $k$: otherwise, (1) lets a zero coordinate vary both ways leaving all others fixed. Write $Z=[n]\setminus S$, $z=|Z|$.

At any such point $x$, a response works if $a\cdot y>0$ for every $a$ with $h_K(a)=a\cdot x=1$, where $h_K$ is the support function. Indeed, the active set in the compact polar is then contained in an open neighborhood with positive dot product, and on the remaining compact set there is positive slack. For every active $a$, its signs agree with $x$ on the nonzero overlaps by unconditionality. With $b_i=|a_i|$ and $b(I)=\sum_{i\in I}b_i$, we have
$$
 b(S)\ge1,\qquad b(I)\le1\quad (|I|\le k).
 \tag{3}
$$
The second bound uses (1) with arbitrary signs.

Each full sign string $\tau\in\{\pm1\}^n$ except the two constant strings will carry one response with signs $\tau$ and positive magnitudes $w_i$. Opposite strings always receive the same magnitudes. If $\tau$ extends the signs of $x$ on $S$, the test is
$$
 \sum_{i\in S} w_i b_i-\sum_{i\in Z}w_i b_i>0.
 \tag{4}
$$
We record three useful rules.

**Small zero set.** If $z<k$, then $b(Z)\le1-1/n$, by adding a largest coefficient from $S$ in (3). Thus any matching extension with all magnitudes one, or with an extra bonus $0<\eta<1/n$ on one coordinate, works. So does one with any single magnitude decreased to $\varepsilon\in(0,1)$ instead. In the last case, if this coordinate $i$ is active then $b(S\setminus\{i\})\ge1-b_i\ge b(Z)$; the added $\varepsilon b_i$ gives strictness unless $b_i=0$, when the original strict test applies. A decrease on $Z$ is harmless.

**One mistaken sign.** Reserve the $n$ opposite pairs having a single sign different from all the others. On each give this exceptional coordinate magnitude $\varepsilon$ and every other coordinate magnitude one. Choose $\varepsilon$ uniformly as follows. There is a $\delta>0$ such that every $x\in K$ has some coordinate $i$ with $|x_i|\le1-\delta$: otherwise compactness and unconditionality give the entire cube. For a full-support point with constant signs, the reserved response wrong only at $i$ works when $0<\varepsilon<\delta$, because
$$
 b(S\setminus\{i\})\ge 1-|x_i|b_i\ge\delta.
$$
This handles both omitted full sign strings. If $z>0$ and a constant extension is desired, one can flip one zero coordinate to get a reserved matching extension.

**Hamming errors.** On a matching extension take magnitudes $M=n+1$ on a high set $H$ and one elsewhere. This works whenever
$$
 |E|<k,\qquad E=H\mathbin{\triangle} S.
 \tag{5}
$$
Indeed, the high part contributes $M D$ to (4), where
$$
 D=b(S\cap H)-b(H\setminus S)= b(S)-b(E)\ge1-b(E)\ge0.
$$
Each $j\in Z\setminus H$ satisfies $b_j\le1-b(E)\le D$, by adding it to $E$. Hence (4)'s left side is at least $(M-n)D+b(S\setminus H)$. If both terms vanish, $b(H\setminus S)=b(S)\ge1$, contradicting the possibility of adding an active coordinate of positive coefficient to $H\setminus S$ in (3). In fact (5) may everywhere be replaced by $\mathbf1_{E\cup\{i\}}\in K$ for every $i$.

## 2. All dimensions at half depth

If $k>n/2$, use the reserved responses and all other available strings with unit magnitudes. We always have $z<k$; the first two rules suffice.

Suppose $n=2k$. On each unreserved opposite pair we can give one coordinate an extra bonus $\eta\in(0,1/n)$ without losing any of the preceding hits for $z<k$. The remaining case is $z=|S|=k$. Now $b(S)=1$, so for every $i\in S,j\in Z$ we have $b_i\ge b_j$ by applying (3) to $S-i+j$. Thus (4) follows as soon as the total magnitudes on $S$ exceed those on $Z$: compare to $\max_{j\in Z} b_j$, treating a zero maximum directly. For constant signs on $S$ take a reserved response exceptional on $Z$. For mixed signs we need just one extension whose bonus lies in $S$.

If $k\ge3$, independently choose a uniform bonus coordinate for each unreserved opposite pair. Each fixed mixed assignment on $S$ has $2^k$ extensions in distinct opposite pairs, at most one reserved (a unique minority coordinate in $S$ is required). The union bound for failure, identifying opposite assignments, is
$$
 \binom{2k}{k}(2^{k-1}-1)\,2^{-(2^k-1)}<1.
$$
For $k=3$ this is $60/128$; for $k\ge4$ even the upper bound $2^{3k-2^k}$ is below one. For $k=2$ label the coordinates $1,2,3,4$. Give the balanced pair with sign classes $\{i,i+1\}$ and its complement bonus coordinate $i$, for each $i=1,2,3$ with cyclic indices on $\{1,2,3\}$. Every two-set with mixed signs is covered: these three pairs respectively cover the two-sets $\{i,4\}$ and $\{i,i-1\}$. This proves the first assertion.

## 3. A covering probability

For the rest assume (2). Set $\ell=k-2$, $\rho=\ell/n$. Choose a random subset $A$ by first choosing its cardinality uniformly in $\{0,\ldots,n\}$ and then choosing uniformly within that layer. For every fixed $Z$ of size $k\le z\le n-k$,
$$
 \Pr(|A\triangle Z|=\ell)\ge
 \frac{2^{n[H_2(\rho)-H_2(z/n)]}}{4(n+1)^3}.
 \tag{6}
$$

To see this take $m$ within one of $(z-\ell)/(1-2\rho)$, of the same parity as $z-\ell$, in $[z-\ell,z+\ell]$. Such an integer exists since the real target is in this interval (use $z+\ell\le n$), and its endpoints have the specified parity. For a fixed $m$-set $A$, the number of $z$-sets $Z$ with $|A\triangle Z|=\ell$ is
$$
 \binom m j\binom{n-m}{\ell-j},\qquad j=\frac{m+\ell-z}2.
$$
The entries are feasible by the bounds on $m$ and $z+\ell\le n$. They differ from $\rho m$ and $\rho(n-m)$ respectively by at most $1/2$.

For $0<\rho<1/2$ a nearest integer $u$ to $b\rho$ has binomial mass $\Pr(\mathrm{Bin}(b,\rho)=u)\ge 1/[2(b+1)]$. Indeed it is the mode $\lfloor(b+1)\rho\rfloor$ or one above; in the latter case the ratio to the mode is
$$
 \frac{b\rho-(u-1)\rho}{u(1-\rho)}
 \ge 1-\frac{1/2-\rho}{u(1-\rho)}\ge\frac12.
$$
Applying this twice and dividing out the common probability weight $\rho^\ell(1-\rho)^{n-\ell}$ shows that the product of binomial coefficients is at least $2^{nH_2(\rho)}/[4(n+1)^2]$. Double-counting, for a fixed $Z$ and uniform $m$-set $A$ the probability of this distance is that product divided by $\binom nz\le 2^{nH_2(z/n)}$. Including the weight $1/(n+1)$ for the chosen layer proves (6).

## 4. Simultaneous assignment

Call a sign string odd if it has an odd number of minus signs on $[n]$ for $n$ even, or on $[n-1]$ for $n$ odd. This convention is unchanged by negation. Keep the reserved pairs as before; on all remaining even strings use unit magnitudes, omitting the two constant strings. Independently for each remaining odd pair take $A$ as in §3 and put $H=[n]\setminus A$, additionally removing $n$ from $H$ when $n$ is odd. Use the high magnitudes of §1 on $H$.

Full-support points are handled since all magnitudes are positive and we made the reservations. If $0<z<k$ and $Z$ meets a parity coordinate, choose an even extension. If this is an omitted constant string, flip a zero to obtain a reserved extension. These work by the small-zero-set rule. If $Z$ meets no parity coordinate then $n$ is odd and $Z=\{n\}$. Take any matching available extension. Even a high response has magnitude one on $Z$ and at least one elsewhere, so (4) holds. An available extension exists since $S$ is nonempty and $z>0$.

Finally each signed support with $k\le z\le n-k$ has at least $2^{z-1}-n\ge2^{z-2}$ unreserved odd extensions, in distinct opposite pairs. Each has an independent opportunity (6) to achieve (5), since
$$
 |H\triangle S|\le |A\triangle Z|+1.
$$
Putting $u=z/n$ and using $\max_{0\le u\le1}(H_2(u)-u)=\log_2(3/2)$ (attained at $1/3$), the chance of no hit for this assignment is at most
$$
 \exp\left(-\frac{2^{\,n[H_2(\rho)-\log_2(3/2)]}}{16(n+1)^3}\right)<3^{-n}.
$$
There are at most $3^n$ signed supports, so a simultaneous assignment exists. The finite criterion follows, and for fixed $c\in(c_*,1/2)$ one may use $k=\lceil cn\rceil$ for all sufficiently large $n$. $\square$

## Context and scope

[Sun and Vritsiou, Proposition 3](https://arxiv.org/pdf/2407.11331#page=4) treat all coordinate cubes of dimension $n-2$; their Theorems 1, 2 and 5 address dimensions three and four, a single $(n-1)$-cube, and extreme points without zero coordinates, respectively. Their separate work on 1-symmetric bodies assumes coordinate permutation symmetry. [Davis's cubical projection results](https://itsdavis.com/solved-conjectures/results/illumination-smooth-planar-products/cubical-projections/) and [Schejter's prescribed-corner conditions](https://hexagonmath.org/pdf/2612.01032v1) concern different projection or corner hypotheses. Our argument needs neither permutation symmetry nor a polytopal or rank-inequality description. It does not settle arbitrary unconditional bodies.

For example, for $2\le k\le n/2$ take the convex hull of $[-1,1]^n\cap kB_1^n$ and all coordinate sign changes of a small Euclidean ball with center $(4/5,3/4,\ldots,3/4)$ and radius $1/20$. Every coordinate $k$-cube remains present, and no $(k+1)$-cube occurs since all added coordinates have absolute value strictly below one. The $k$-cube corners with zeros elsewhere remain exposed by their signed support sums. There is also a round exposed patch near the all-positive diagonal normal, where the ball strictly wins; the support function near this normal distinguishes coordinate one. Thus this class includes nonpolytopal, non-permutation-invariant examples of exactly the stated depth with zero coordinates at some extreme points.

An independent exact arithmetic check replayed the selection of the cardinality layer and the two binomial point-mass inequalities for all 19,345 triples in the indicated ranges with n at most 65. The proof does not depend on that finite check.
