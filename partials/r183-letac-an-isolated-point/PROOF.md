# Fairness of a short arithmetic progression with one distant point

> **Scope correction (22 December 2026).** The trinomial D=1 case and the three-point companion are covered by [Baravelli, Theorem 1](https://hexagonmath.org/pdf/2611.00674v2). Only D≥2, b∤n, arbitrary weights under the stated growth condition remains a candidate distinct contribution. Proof review remains pending.


*Research draft · 12 December 2026 · proposed proof, pending independent review*

Let $X,Y$ be independent integer-valued random variables of finite support.
Suppose $X+Y$ is uniform on its support. Letac's question, also
[Green's Problem 28](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf),
asks whether both summands must be uniform on their supports.

**Proposed theorem.** Suppose that up to translation and reflection the support
of $X$ is
$$
\{0,b,2b,\ldots,Db\}\cup\{n\},\qquad b,D\ge1,\quad n>Db.
$$
Both summands must be uniform if
$$
\frac nb\ \ge\ 10^{10D}\log(3n)\log\log(3n). \tag{1}
$$
[Yu](https://doi.org/10.5281/zenodo.24803286) already covers the case $b\mid n$ without a growth restriction. After division by $b$ the support then consists of an initial interval and one point, and the only point beyond the gap reflects to 0. Our proposed extension concerns the remaining spacings.

All logarithms are natural. The constant is chosen for a transparent estimate.
In particular, for each fixed $D$ it suffices to have
$n\ge C_D b\log(2b)\log\log(3b)$, by eventual monotonicity of
$n/(\log(3n)\log\log(3n))$ and enlarging $C_D$ for bounded $b$.
There is no bound on the size or diameter of the support of $Y$.

For $D=1$ the result treats every fixed spacing $b$ for all sufficiently large
$n$, and allows $b$ to grow almost linearly with $n$. For $b=1$ the length of
the progression can grow as a small constant times $\log n$.
For reduced spacing three, [a separate argument](trinomials.md) removes
the size restriction entirely in the three-point case.

## Context and scope

The polynomial formulation appears in
[Ghidelli](https://arxiv.org/abs/2209.09843),
[Hare](https://arxiv.org/abs/2307.07363) and
[Nguyen Xuan, Pham and Pham Lan](https://arxiv.org/abs/2609.09215).
Ghidelli settled the factor $1+a x^2+x^5$.
[Dvorsky, §1](https://arxiv.org/abs/2608.19173v2) treats
$1+a x^2+x^n$ for large odd $n$ and cites his companion work for the
remaining odd degrees. He explicitly discusses the cases of general fixed
spacing and a general short part. The proposal here is the uniform theorem
above and a sparse variant below. It gives no improvement in the previously
settled spacing-two trinomial cases. The unrestricted Letac problem, including
trinomials with two comparable gaps in general, is outside this claim.

The proof uses the roots of **all algebraic conjugates** of the short part.
An initial run of ones along a single progression forces all inverse roots
to be small. An inverse root near the unit circle forces many roots of
the product inside that circle, so Jensen's formula limits the size of its
Galois orbit. The Schinzel–Zassenhaus theorem then forces those inverse roots
to be roots of unity.

## 1. Normalization and the initial run

Translate both minima to zero, reflecting both variables first if needed.
Divide each probability generating polynomial by its constant term. Write
$$
P(z)=H(z^b)+z^n,\qquad H(w)=1+\sum_{i=1}^D a_i w^i,\qquad F=PQ.
$$
Here $P$ corresponds to $X$, and $Q$ to $Y$. Indeed $F$ has only zero and
one coefficients since the sum is uniform and $F(0)=1$. All coefficients of
$P,Q$ lie in $[0,1]$ by nonnegativity and the unit constant terms. Their
leading coefficients multiply to one and hence both equal one. This justifies
the displayed coefficient at $z^n$. Once $P$ is binary, the recursion
$Q=F/P$ at zero gives integer coefficients for $Q$, hence it is binary as well.

Write $f_j=[z^j]F$ and $q_j=[z^j]Q$, with negative indices giving zero.
Allow zero interior coefficients of $H$ temporarily, always keeping $a_D>0$.
Put $a_0=1$, $S=\{i:a_i>0\}$. If $a_D=1$ and $S=D-S$, then $P$ is binary.
In fact the term $a_Dq_0$ exhausts $f_{Db}$, so $q_{ib}=0$ for every
$i\in S\setminus\{0\}$ by reflection of the indices. If some $a_i$ is
fractional, the first such $i$ gives an integer $f_{ib}$ equal to $a_i$
plus an integer. To see the integrality of all earlier $q_{jb}$, use the
coefficient recursion in increasing order for $jb<n$.

In the full progression case we may therefore assume $a_D<1$. We have
$$
f_{jb}=1\qquad(0\le jb<n). \tag{2}
$$
Indeed, a zero at $jb$ forces $q_{(j-i)b}=0$ for $0\le i\le D$ by
positivity. Then $f_{(j-1)b}=a_D q_{(j-1-D)b}<1$, forcing a zero one step
earlier, which is impossible by descent.

**Sparse variant.** The same descent proves (2) whenever
$$
\sum_{i\in S:\ i+1\notin S}a_i<1. \tag{3}
$$
Only those terms can survive in the preceding digit. Thus the theorem also
allows holes in the short progression under (3). In fact the remaining proof
only needs (2), even if (3) fails.

## 2. A bound for every inverse root

All coefficients of $P,Q$ are algebraic integers since these are monic
factors of a monic integer polynomial. Work in a finite Galois extension of
$\mathbb Q$ containing their coefficients and the roots of $w^D H(1/w)$.
For every automorphism $\sigma$, put
$$
H_\sigma(w)=\prod_{i=1}^D(1-\lambda_i w),\qquad
P_\sigma(z)=H_\sigma(z^b)+z^n.
$$
The $\lambda_i$ depend on $\sigma$. They are nonzero algebraic integers.
We have $P_\sigma Q_\sigma=F$ in every embedding.

Set $m=n/b$. We first prove that for any $\lambda=\lambda_i$ with
$|\lambda|>1$ and $\delta=\min(1,\log|\lambda|)$,
$$
\delta m<3(D+1)\log(24D/\delta). \tag{4}
$$
Choose $s\in[\delta/3,2\delta/3]$ at distance at least $\delta/(12D)$
from all the $\log|\lambda_j|$. The total length excluded is at most
$\delta/6$. On the circle of radius $r=e^{-s/b}$ use the norm
$\|U\|_r=\sum_{j\in\mathbb Z}|u_j|r^j$ for Laurent series
$U=\sum u_j z^j$. This norm is submultiplicative. The geometric expansion
in the appropriate direction gives
$$
\|(1-\lambda_j z^b)^{-1}\|_r
=\frac{1}{|1-|\lambda_j|r^b|}\le 24D/\delta .
$$
For $\lambda$ itself the bound is $3/\delta$, since
$\log|\lambda|-s\ge\delta/3$. Consequently for
$U=z^n/H_\sigma(z^b)$,
$$
\|U\|_r\le t:=e^{-\delta m/3}(24D/\delta)^D .
$$

Suppose $t\le\delta/20$. Put $B=(1-z^b)F$. Every coefficient of $B$ has
absolute value at most one. For any Laurent series $V$ of finite norm,
$|[z^0]BV|\le\|V\|_r$, since $r<1$ and $B$ uses only nonnegative powers.
Consider the identity on this circle
$$
\frac{B}{1-\lambda z^b}(1+U)^{-1}
=(1-z^b)Q_\sigma(z)\frac{H_\sigma(z^b)}{1-\lambda z^b}.
$$
The right side is a polynomial with constant term one. On the left,
replacing $(1+U)^{-1}$ by one changes the constant term by at most
$(3/\delta)t/(1-t)\le3/19$. But the resulting constant term is
$$
-\sum_{j\ge1}\lambda^{-j}[z^{bj}]B,
$$
whose modulus, by (2), is at most
$e^{-\delta m}/(1-e^{-\delta})\le2e^{-\delta m}/\delta\le1/10$.
This contradicts the constant term one. Thus $t>\delta/20$, giving (4).

## 3. Counting conjugates

For clarity define
$$
L=D3^D,\qquad \eta=(100L)^{-1},\qquad K=\eta/10,\qquad
A=\log(3n).
$$
We use three numerical consequences of (1), verified in Section 5.
$$
\begin{aligned}
m&\ge 3(D+1)\eta^{-1}\log(24D/\eta),\\
m&\ge 12D K^{-2} A,\\
m&\ge 180D(D+1)K^{-1} A\log(1440 D^2 K^{-1} A).
\end{aligned} \tag{5}
$$
The first and (4) imply $|\lambda_j|<e^\eta<2$ in every embedding.

**Root count.** If one inverse root of $H_\sigma$ has modulus at least
$e^{-\eta}$, then $P_\sigma$ has at least $Kn$ distinct roots of modulus
less than $e^{-1/n}$.

To prove this, observe that $|H_\sigma'|\le 2D3^{D-1}\le L$ throughout
the closed unit disk. At the point of the unit circle aligning that
inverse root with the positive real axis, one factor has modulus at most
$2\eta$, so $|H_\sigma|\le2\eta 3^{D-1}<1/4$. The maximum modulus on
the circle is at least one since $H_\sigma(0)=1$. Choose a point $e^{i\theta}$
there with $w=H_\sigma(e^{i\theta})$ of modulus $1/4$.

Among the $n$ roots $z_0$ of $z_0^n=-w$, take those with
$b\arg z_0$ at angular distance at most $\eta$ from $\theta$ modulo
$2\pi$. The $b$ disjoint arcs in the original angle each have length
$2\eta/b$. Thus there are at least $n\eta/\pi-b\ge Kn$ such roots
by the second bound of (5), which implies $m\ge10/\eta$.
This count requires no coprimality.

Use the local variable $z=z_0 e^{u/n}$, $|u|\le1/5$. Then
$z^n=-w e^u$ and $|z|<e^{-1/n}$. We have
$$
|z^b-e^{i\theta}|\le\eta+(\log4+1/5)/m\le2\eta.
$$
Indeed the change from the direction of $z_0^b$ comes from the exponential
of $(-\log4+u)/m$, and the segment from zero to that exponent lies in
the closed left half-plane. Hence $|H_\sigma(z^b)-w|\le2L\eta=1/50$.
On $|u|=1/5$, the Taylor series gives
$|e^u-1|\ge1/5-(e^{1/5}-1-1/5)>1/10$.
Rouché's theorem applied to $w(1-e^u)$ gives a zero of $P_\sigma(z)$
in each such disk in the local variable. Their images are disjoint by
angular separation, proving the count.

**Orbit bound.** Jensen's formula on $|z|=e^{-1/(2n)}$, using
$F(0)=1$ and $|F(z)|\le (1-e^{-1/(2n)})^{-1}\le3n$, bounds the number
of roots of $F$ in $|z|<e^{-1/n}$ by $2n A$. Each root counted contributes
at least $1/(2n)$ to Jensen's sum.

Let $R$ be the number of distinct polynomials $H_\sigma$ having an inverse
root of modulus at least $e^{-\eta}$. Two different such polynomials give
$P_\sigma$ with at most $Db$ common roots, by taking the difference.
If $R\ge h=\lceil5K^{-1} A\rceil$, choose $h$ of them. Their union of
roots in the smaller disk has size at least
$$
hKn-\binom h2 Db\ \ge\ \tfrac34 hKn>2n A,
$$
since $h\le6K^{-1} A$ and $m\ge 12D K^{-2} A$. All these roots belong
to $F$, a contradiction. Therefore $R<5K^{-1} A$.

Fix an inverse root $\alpha$ of the original $H$. Each conjugate of
$\alpha$ occurs among the inverse roots in our embeddings. At most $DR$
of them have modulus at least $e^{-\eta}$, and each has modulus below
$e^\eta$. Since the absolute norm of $\alpha$ is a positive integer,
there can be at most $DR$ remaining conjugates. Hence
$$
d=[\mathbb Q(\alpha):\mathbb Q]\le2DR<10D K^{-1} A. \tag{6}
$$

## 4. Concluding the proof

By [Dimitrov, Theorem 1](https://arxiv.org/abs/1912.12545)
([accepted by the Annals of Mathematics on 27 August 2026](https://annals.math.princeton.edu/articles/22975)),
a nonzero
algebraic integer of degree $d>1$ which is not a root of unity has a
conjugate of modulus at least $2^{1/(4d)}$. The same lower bound for
$d=1$ follows directly. Such a conjugate would have
$\delta\ge1/(6d)>K/(60D A)$ by (6). Inserting this into (4) contradicts
the last bound in (5).

Thus every inverse root of $H$ is a root of unity. In particular $a_D=1$,
and $H$ is reciprocal because its roots have modulus one and its
coefficients are real. Its support is symmetric, so Section 1 proves
fairness. This proves the theorem, including the sparse variant.

## 5. Numerical constants

For $n\ge3$ write $y=\log A>3/4$. For $D\ge1$ we have
$D\le2^D$, $D+1\le2^D$, $L\le6^D$, $K^{-1}\le6000^D$.
The right sides of (5) are bounded respectively by
$$
3300D\,12^D,\qquad 12\cdot2^D 6000^{2D}A,\qquad
4680 D^2(D+1)6000^D A y .
$$
Here $\log(2400DL)\le11D$ and
$\log(1440D^2 K^{-1} A)\le18D+y\le26Dy$.
Each bound is at most $10^{10D} A y$. If $n=2$, (1) is impossible.

## Audit notes

The only deep external input in this proof is the Schinzel–Zassenhaus
theorem. The orbit argument counts **distinct** short polynomials and
subtracts pairwise overlaps of their root sets. The Laurent argument uses
the original binary digits of $F$ in every embedding. It makes no sign
assumption on conjugate cofactors.

A topic and source check against the Kiwi catalog and the comparison
repository [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures)
found no matching result. The arXiv search included unfair 0–1 polynomials,
trinomials, and Letac's question. Independent and unindexed work remains
possible.

Run `python3 partials/r183-letac-an-isolated-point/checks/replay.py` from the repository root.
It checks the initial-run recursion on a quarter-grid through degree five,
the exterior Laurent expansion with exact remainders for linear short
parts, and rational bounds for the numerical constants. These are finite
consistency checks. The uniform analytic and Galois arguments rely on
the proof above.
