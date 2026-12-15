# The secondary exponent in Erdős's cofactor problem

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

For a finite set $A$ of positive integers put
$$
M(A)=|\{a/\gcd(a,b):a,b\in A\}|,\qquad
h(n)=\min_{|A|=n}M(A).
$$

**Theorem.** There is an absolute $c>0$ such that for every sufficiently large $n$,
$$
h(n)\ \ge\ \sqrt n\,\exp(c\sqrt{\log n}).
$$
Together with [Schmitt et al., Theorem A.1](https://arxiv.org/pdf/2607.09474v1#page=11), this gives
$$
\boxed{\displaystyle \log\!\left(\frac{h(n)}{\sqrt n}\right)
              =\Theta(\sqrt{\log n}).}
$$
This determines the order of the logarithm of the secondary factor, not its leading constant or $h(n)$ up to bounded multiplicative factors.

[Erdős (1973), §5, p. 125](https://www.renyi.hu/~p_erdos/1973-21.pdf#page=9) asked to improve (5.2) and to determine the power exponent; see [problem 539](https://www.erdosproblems.com/539). The power exponent $1/2$ already follows from the cited upper bound of Schmitt, Gehrunger, Dekoninck, Bérczi, Kreitner, Price and Holmes (July 2026). [Granville and Roesler (1999)](https://dms.umontreal.ca/~andrew/PDF/Roesler.pdf) gave the vector formulation below; see also [Holzman, Lev and Pinchasi (2008)](https://holzman.net.technion.ac.il/files/2012/09/project.pdf) for low-dimensional bounds. [Kitamura (September 2026)](https://github.com/KitaKen1/erdos-539-sqrt-disproof/blob/78e0a02a462321e110c182b58e48dbbb8280ad4b/README.md) established $h(n)/\sqrt n\to\infty$ using weak polynomial Freiman–Ruzsa dimension reduction and fixed-dimensional induction with dependent random choice. We keep that dimension reduction. Our quantitative input instead uses a common pivot for both signs and a product inequality for fibers. The uniformity in the dimension is essential.

## A local estimate in every dimension

For a vector $v$ write $v_+$ for its coordinatewise positive part. For a finite nonempty $F\subset\mathbb R^d$, $x\in F$ and $\sigma\in\{+1,-1\}$, put
$$
P_\sigma(x;F)=|\{(\sigma(y-x))_+:y\in F\}|,\qquad
Q(F)=\max_{x\in F} P_+(x;F)P_-(x;F).
$$
Write $n=|F|$, $L=\log n$ and $\Delta=\log Q(F)-L$. All logs are natural unless indicated. Each $y$ can be recovered from $x$ and its two images, so $\Delta\ge0$.

**Lemma 1 (balanced pivot).** Some $b\in F$ satisfies
$$
\log P_\sigma(b;F)\ \ge\ L/2-E,\qquad E=10d\log(L+2)
$$
for both signs.

*Proof.* For $y\in F$ let
$$
h_i(y)=\log\frac{|\{u\in F:u_{<i}=y_{<i}\}|}
                     {|\{u\in F:u_{\le i}=y_{\le i}\}|}
\quad(1\le i\le d),
$$
using prefixes of the coordinate list. These numbers are nonnegative and sum to $L$. Fix a sign $\sigma$. If at least $n/2$ points violate the required bound, choose a subset $G$ of those points of size at least $n/[2(L+1)^d]$ with a common profile $a_i=\lfloor h_i(y)\rfloor$. This is possible since each profile entry has at most $1+\lfloor L\rfloor$ values.

For any $S\subseteq[d]$ and prescribed values $y_S$, the number of matching points in $G$ is at most
$$
n\exp\!\left(-\sum_{i\in S}a_i\right).
$$
Indeed, follow prefixes in the uniform distribution on $F$, at every step keeping only prefixes compatible with the prescription so far and extendible to $G$. On a prescribed step $i$ the unique allowed successor of any retained prefix, if extendible to $G$, has conditional probability at most $e^{-a_i}$, by taking a witness in $G$ with that successor prefix. Unprescribed steps do not increase mass.

For $x,y\in G$ put $S(x,y)=\{i:\sigma(y_i-x_i)\ge0\}$. This includes ties, so $S(x,y)\cup S(y,x)=[d]$. At least half the ordered pairs have $\sum_{i\in S(x,y)}a_i\ge (L-d)/2$. For fixed $x$ and fixed $S=S(x,y)$ the positive-part image determines $y_S$, including all ties in $S$. Thus, for each $x$, at most $2^dP_\sigma(x;F)n\exp(-(L-d)/2)$ points $y$ can form such pairs with it. Consequently
$$
\max_{x\in G}P_\sigma(x;F)\ \ge\
\frac{\exp((L-d)/2)}{4\cdot 2^d(L+1)^d}\ \ge\ \exp(L/2-E),
$$
a contradiction. Fewer than half the points fail for each sign, giving the common pivot. $\square$

**Lemma 2 (pivot product).** For an absolute $B$ and all $d\ge1$,
$$
\Delta\ \ge\ b_d L-Bd,\qquad b_d=\frac1{16d-8}.
\tag{1}
$$

*Proof.* Induct on $d$ with $B$ a sufficiently large absolute constant specified by the estimates below. In one dimension a median gives $Q(F)\ge n^2/4$, which suffices. For $d\ge2$ we may assume $b_d L>Bd$, since otherwise the assertion is trivial. Hence $L>8Bd^2$; in particular, by choosing $B$ large, $E\le L/8$ and $d\log 2<L/4$ uniformly. For the former assertion, $d\log(L+2)/L\le \log(L+2)/\sqrt{8BL}$ in this range. We may also assume $\Delta<L/8$.

Take the pivot $b$ from Lemma 1. The product bound at $b$ now gives
$$
\log P_\sigma(b;F)\le L/2+\Delta+E.
$$
Partition $F$ by $S=\{i:u_i>b_i\}$ for $u\in F$, and take a largest class of size $n_0\ge n2^{-d}$. Write $C,D$ for its projections to $S,S^c$, with respective sizes $p,q$. Since the first projection is determined by the positive image at $b$ and the second by the negative image,
$$
\log p+\log q\le L+\Delta,\qquad
\max(\log p,\log q)\le L/2+\Delta+E\le 3L/4.
\tag{2}
$$
Both $r=|S|$ and $s=d-r$ are positive: otherwise $n_0\le e^{3L/4}$, a contradiction.

Regard the class as a bipartite graph in $C\times D$. Write $C_y=\{x:(x,y)\text{ is an edge}\}$. At least $n_0/2$ edges belong to fibers with $m_y=|C_y|\ge n_0/(2q)$. In each such fiber at least half the vertices $x$ satisfy
$$
P_+(x;C_y)P_-(x;C_y)\ \ge\
\exp(-Br)\left(\frac{n_0}{4q}\right)^{1+b_r}.
\tag{3}
$$
Indeed, if at least $m_y/2$ failed, apply induction to the subset of failures and use monotonicity of each local count under enlarging the set, obtaining a contradiction.

Call the resulting at least $n_0/4$ edges good. Classify them by $x$ and by $\lfloor\log_2 P_+(x;C_y)\rfloor$, which has at most $H=1+\lfloor\log_2 n\rfloor$ values. Thus some fixed $x$ and one bucket give a set $D'$ of at least $n_0/(4pH)$ neighbors. For $y\in D'$ abbreviate $U_y^\sigma=P_\sigma(x;C_y)$. Since all the $U_y^+$ lie in one dyadic bucket,
$$
\left(\min_{y\in D'}U_y^+\right)\left(\min_{y\in D'}U_y^-\right)
\ \ge\ \tfrac12\min_{y\in D'}(U_y^+U_y^-).
$$
Take $y'\in D'$ attaining $Q(D')$. For either sign, independently,
$$
P_\sigma((x,y');F)\ \ge\
\left(\min_{y\in D'}U_y^\sigma\right)P_\sigma(y';D').
$$
For each distinct second-block image at $y'$ take one representing $y\in D'$ and use all points of $C_y\times\{y\}$. Distinct second-block images give disjoint collections. Moreover $(x,y')\in F$, since $y'$ is a neighbor of $x$.

Multiply the two inequalities and apply (3) and induction on $D'$. This gives
$$
\begin{aligned}
L+\Delta\ \ge\ &
(1+b_r)(L-d\log2-\log q-\log4)\\
&+(1+b_s)(L-d\log2-\log p-\log(4H))-Bd-\log2.
\end{aligned}
$$
In the two terms with coefficient $1$ use the sum bound in (2). In the remaining terms use the individual bounds in (2), and
$$
b_r+b_s\ \ge\ \frac{4}{16d-16}=z,\qquad L/2-\Delta-E>0 .
$$
As $1+b_j\le2$, for an absolute $C_1$ this yields
$$
2\Delta\ \ge\ z(L/2-\Delta-E)-Bd-C_1(d+\log(L+2)).
$$
Crucially $zE=O(\log(L+2))$, not $O(d\log(L+2))$. Dividing by $2+z$ gives
$$
\Delta\ \ge\ \frac{L}{16d-14}-\frac{Bd}2-C_2(d+\log(L+2)),
$$
with $C_2$ independent of $B$. The difference $1/(16d-14)-b_d$ is at least $6/(256d^2)$. Also
$$
C_2(d+\log(L+2))\le \frac{6L}{256d^2}+C_3d
$$
for an absolute $C_3$: use $\log(L+2)\le2\log d+\log(2+L/d^2)$ and sublinearity of the logarithm. Taking $B\ge2C_3$ as well as meeting the earlier absolute requirements proves (1). $\square$

## From dimension to cofactors

We use the weak polynomial Freiman–Ruzsa theorem over the integers in the following difference-set form. If a nonempty finite $F\subset\mathbb Z^m$ satisfies $|F-F|\le K|F|$, it has a subset $F'$ of size at least $K^{-17}|F|$ and affine rank at most $(40/\log 2)\log K$. See [the precise theorem weak_PFR_int](https://github.com/teorth/pfr/blob/33488bffbe72da5f8939701e89d1ccc0d6954ce6/PFR/WeakPFR.lean) and [proof blueprint](https://github.com/teorth/pfr/blob/33488bffbe72da5f8939701e89d1ccc0d6954ce6/blueprint/src/chapter/weak_pfr.tex); compare [Gowers, Green, Manners and Tao, Theorem 1.3](https://arxiv.org/abs/2311.05762). Only absolute constants in place of $17$ and $40/\log 2$ are needed.

Let $F$ be the prime-exponent vectors of the $n$ elements of $A$, using a nonempty finite list containing all relevant primes. Then
$$
M:=M(A)=|\{(u-v)_+:u,v\in F\}|,\qquad |F-F|\le M^2,
$$
because a difference is determined by its positive and negative parts. Put $K=M^2/n\ge1$ and $k=\log K$. Apply the quoted theorem and put $d=\max(1,\operatorname{rank}_{\rm aff} F')\ll k+1$. There are $d$ original coordinates whose projection $\pi$ is injective on $F'$: choose independent rows of a basis matrix for its direction space, or any one coordinate if the rank is zero. Integer rank here agrees with real dimension by rational row reduction. Coordinate projection commutes with positive part, so $Q(\pi F')\le M^2$. By (1),
$$
L+k\ \ge\ (1+b_d)(L-17k)-Bd.
$$
Thus $b_d L\ll k+d$, whence $L\ll(k+1)^2$. For sufficiently large $n$ this says $k\gg\sqrt L$, and $M=\sqrt n\,e^{k/2}$ proves the theorem. $\square$

**Companion:** [Fixed-dimensional exponents](FIXED-DIMENSION.md).
