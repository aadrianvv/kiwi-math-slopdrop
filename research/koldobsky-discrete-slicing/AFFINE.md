# Linear affine discrete slicing without a symmetry hypothesis

Research draft. Proposed argument, pending independent review.

**Theorem.** Let $K\subset\mathbb R^n$ be compact and convex, $n\ge2$, and write $G(S)=\#(S\cap\mathbb Z^n)$. For every $1\le k<n$ there is an affine lattice $k$-plane $H$ such that
$$
 G(K)^{k/n}\le (Cn)^{n-k}G(K\cap H), \tag{1}
$$
where $C$ is an absolute constant. No centering, symmetry or spanning assumption is needed.

[Freyer–Henk, *Bounds on the Lattice Point Enumerator via Slices and Projections*, Theorem 1.4](https://doi.org/10.1007/s00454-021-00310-7) gave $O(n^2)$ in codimension one and $O(n)$ under origin symmetry. [Freyer–Henk, *Polynomial bounds in Koldobsky's discrete slicing problem*, Theorem 3.1](https://arxiv.org/pdf/2303.15976#page=5) subsequently gave $(C\omega(n))^{n-k}$ in the generality of convex bodies, with $\omega(n)$ the flatness constant. Their Lemma 3.2 and equation (4.11) also discuss volume-based estimates; (1) is instead normalized by **cardinality**. Our bound replaces $\omega(n)$ by $n$ directly. In codimension one the order is sharp even under origin symmetry by the [companion construction](CARDINALITY-SHARP.md). We do not assert sharpness for every $k$; for instance the line case has constant one by Rabinowitz, as recalled after Freyer–Henk's Theorem 3.1.

## A positive-mass slab

We prove a distributional statement. Set $N=G(K)$, $R=\max(1,N)^{1/n}$, and
$$
 m=2^{23}n,\qquad L=64mR.
$$
For any probability measure $\mu$ supported on $K$ and any $y\in K$, there exists $u\in\mathbb Z^n\setminus\{0\}$ with
$$
 \mu\{x:|u\cdot(x-y)|\le L\}\ge 1/16 . \tag{2}
$$
In the lattice-free case, this only puts a fixed fraction of a prescribed measure in one slab. It does **not** put the entire body in the slab, and does not prove linear flatness.

Assume (2) fails for every nonzero $u$.

### Sampling

We can select $x_1,\ldots,x_m$ in $K$, allowing repetitions, so that for $v_j=x_j-y$,
$$
 \#\{j:|u\cdot v_j|\le L\}\le m/8
 \quad\text{for all }0\ne u\in\mathbb Z^n. \tag{3}
$$
Indeed, sample independently from $\mu$ and require the empirical proportion for each of the countably many defining halfspaces (including both open and closed versions) to differ from its true value by at most $\xi=1/32$. The slabs are differences of two nested halfspaces, so this suffices.

Here are details of the sampling estimate. The number of halfspace traces on $2m$ labeled points is at most
$$
 T=\sum_{j=0}^{n+1}\binom{2m}{j}\le(2em/(n+1))^{n+1}
$$
by Sauer–Shelah, since no $n+2$ points can be shattered: an affine dependence gives two disjoint nonempty subsets with intersecting convex hulls. Repetitions cannot increase the dimension. The trace bound follows also by induction, counting restrictions after discarding one point and counting a second time the restrictions occurring both with and without that point; the latter family has shattering dimension smaller by at least one.

If some halfspace violates the empirical requirement, then with conditional probability at least $1/2$ an independent copy of the sample is within $\xi/2$ of the true proportion for the first violating halfspace, by Chebyshev and $m\xi^2\ge2$. Hence the failure probability is at most twice that of a difference exceeding $\xi/2$ between the empirical proportions on two samples. Swapping the two samples independently in each of the $m$ pairs preserves the joint law. Given the $2m$ original points, a fixed trace has swapped difference distributed as $1/m$ times a sum of independent random signs with coefficients of absolute value at most one. The two-sided tail is at most $2e^{-m\xi^2/8}$. The original failure probability is thus at most $4T e^{-m\xi^2/8}<1$ with the chosen $m$. This proves (3).

### Two bases and a density bound

No real linear hyperplane can contain more than $m/8$ of the $v_j$. Indeed, if its unit normal is $w$, there exist nonzero integer vectors arbitrarily close to positive integer multiples of $w$: partition the unit cube into arbitrarily small boxes and subtract two multiples of $w$ with fractional parts in the same box. For approximation error below one the resulting integer vector is nonzero. Taking the error small enough to handle the finitely many $v_j$ in the hyperplane would contradict (3) if there were more than $m/8$ of them. In particular we may select two disjoint sets of basis indices, since after deleting $n$ indices there are still more than $m/8$ left.

Let $V$ be the matrix of the $m$ columns $v_j$ and set $M=VV^T/m$. By (3), every nonzero $u\in\mathbb Z^n$ has $\|M^{1/2}u\|\ge L/2$. Minkowski's first theorem applied to the open cube with coordinate radii $L/(2\sqrt n)$ and lattice $M^{1/2}\mathbb Z^n$ implies
$$
 (\det M)^{1/(2n)}\ge L/(2\sqrt n).
$$
Cauchy–Binet, summing over **index sets** of size $n$ even with repeated columns, gives
$$
 \sum_{|I|=n}(\det V_I)^2=m^n\det M.
$$
Thus there is an $I$ with
$$
 |\det V_I|^{1/n}\ge
 \sqrt m\,(\det M)^{1/(2n)}\binom mn^{-1/(2n)}
 \ge L/(2\sqrt e)>L/4. \tag{4}
$$
Choose the second basis outside this $I$.

Let $T_1,\ldots,T_m$ be independent uniform random variables on $[0,1/m]$. The random point
$$
 Y=y+\sum_{j=1}^m T_jv_j
$$
is in $K$ by convexity, since $\sum T_j\le1$. It has a compactly supported continuous density $f$: each of the two disjoint bases contributes an independent bounded density on a parallelepiped, and their convolution is continuous by continuity of translations in $L^1$. Further convolution with a probability measure and translation preserve continuity. Its support is contained in $K$. By (4) and the uniform density for the $I$-summand,
$$
 \|f\|_\infty\le m^n/|\det V_I|\le (4m/L)^n=(16R)^{-n}. \tag{5}
$$

### Fourier tail via a quantile and congruences

For $u\in\mathbb Z^n$, let $p(u)$ be the $(3m/4)$-th smallest of the values $|u\cdot v_j|$. For $u\ne0$, (3) gives $p(u)>L$. At least $m/4$ of the values are at least $p(u)$, so the Fourier transform with phase $e^{-2\pi i u\cdot x}$ satisfies
$$
 |\widehat f(u)|\le (m/p(u))^{m/4}, \tag{6}
$$
since a uniform $[0,1/m]$ variable at frequency $t\ne0$ contributes an absolute factor at most $\min(1,m/|t|)$.

For $r\ge L$ we claim
$$
 \#\{u\in\mathbb Z^n:p(u)\le r\}\le\lceil2r/L\rceil^n . \tag{7}
$$
Put $q=\lceil2r/L\rceil$. If two distinct such vectors $u,u'$ coincided modulo $q$, then at least $m/2$ indices would satisfy both $|u\cdot v_j|\le r$ and $|u'\cdot v_j|\le r$. For these indices the nonzero integer vector $(u-u')/q$ would have absolute pairings at most $2r/q\le L$, contradicting (3), including in the case of equality. Thus reduction modulo $q$ is injective.

Split all $u\ne0$ into ranges $2^a L<p(u)\le2^{a+1}L$, $a=0,1,\ldots$. The ceiling in (7) for their upper endpoint is exactly $2^{a+2}$. From (6) and (7),
$$
 \sum_{u\ne0}|\widehat f(u)|
 \le\sum_{a\ge0}2^{(a+2)n}\,2^{-(a+6)m/4}
 =\frac{2^{2n-3m/2}}{1-2^{n-m/4}}<1/2 .
$$
The periodization $\sum_{z\in\mathbb Z^n}f(x+z)$ is continuous by compact support and has Fourier coefficients $\widehat f(u)$. The absolutely convergent Fourier series is therefore equal to it everywhere by uniqueness, including at zero. Since $\widehat f(0)=1$,
$$
 \frac12<\sum_{z\in\mathbb Z^n} f(z)
 \le N(16R)^{-n}\le16^{-n}
$$
by (5). This contradiction proves (2).

## Passing to sections

If $N=0$ there is nothing to prove in (1). Otherwise take $\mu$ uniform on $K\cap\mathbb Z^n$ and choose $y$ in this set. For the $u$ from (2) the integer $u\cdot(x-y)$ has at most $2\lfloor L\rfloor+1$ possible values in the slab. One corresponding affine lattice hyperplane contains at least
$$
 \frac{N}{16(2\lfloor L\rfloor+1)}\ge\frac{N^{(n-1)/n}}{Cn}
$$
of the points, proving the codimension-one claim.

Each selected hyperplane has a lattice point and an integral normal, so its lattice is a translate of a rank-$(n-1)$ lattice in its direction space. Translate and choose lattice coordinates there, and repeat with the compact convex section, which need not have full dimension. Denoting by $N_d$ the counts in the successive affine $d$-planes, we have
$$
 N_d^{(d-1)/d}\le Cd\,N_{d-1}\qquad(k<d\le n).
$$
Raising to $k/(d-1)$ and telescoping gives
$$
 N^{k/n}\le N_k\prod_{d=k+1}^n(Cd)^{k/(d-1)}
 \le (Cn)^{n-k}N_k.
$$
This concludes the proof.
