# Positive differences in fixed dimension: the sharp exponents

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

For finite $F\subset\mathbb R^d$, write
$$
D(F)=\{(x-y)_+:x,y\in F\},
$$
where positive part is taken coordinatewise. We determine, up to multiplicative constants depending on $d$, the minimum of $|D(F)|$ for every fixed $d$. This is the geometric formulation of [Granville and Roesler (1999)](https://dms.umontreal.ca/~andrew/PDF/Roesler.pdf) and [Holzman, Lev and Pinchasi (2008)](https://holzman.net.technion.ac.il/files/2012/09/project.pdf). The latter prove lower bounds with powers $3/5$ in dimension three and $6/11$ (with a logarithmic loss) in dimension four. [Kitamura (September 2026)](https://github.com/KitaKen1/erdos-539-sqrt-disproof/blob/78e0a02a462321e110c182b58e48dbbb8280ad4b/README.md) proved a strictly super-square-root power for every fixed dimension. Our upper construction modifies the separated suspension of [Schmitt et al., Appendix A.1, Lemma A.6 (July 2026)](https://arxiv.org/pdf/2607.09474v1#page=11): the two component sets may now have different dimensions and we need no extra coordinate for the layer index.

Define
$$
\alpha_1=1,\qquad
\alpha_d=\min_{\substack{r+s=d\\r,s\ge1}}
\frac{\alpha_r+\alpha_s}{1+\alpha_r+\alpha_s}\qquad(d\ge2).
$$

**Theorem.** For every fixed $d\ge1$ and all $n\ge1$,
$$
\min_{\substack{F\subset\mathbb R^d\\|F|=n}}|D(F)|
\ \asymp_d\ n^{\alpha_d}.
$$
The same holds for nonnegative integer vectors, hence also for the minimum number of cofactors $a/\gcd(a,b)$ on sets of $n$ positive integers supported on at most $d$ primes in total.

In particular $\alpha_2=2/3$, $\alpha_3=5/8$, $\alpha_4=4/7$, $\alpha_5=31/55$. For all $d$, $\alpha_d\ge d/(2d-1)$, with equality exactly for powers of two. Indeed, $\alpha_d>1/2$ by induction. Setting $t_d=1/(2\alpha_d-1)$ gives
$$
t_1=1,\qquad t_d=\max_{r+s=d,\ r,s\ge1}
\left(1+\frac{4t_rt_s}{t_r+t_s}\right).
$$
Since $4uv/(u+v)\le u+v$ with equality only if $u=v$, induction gives $t_d\le2d-1$, with equality precisely when both children attain equality and have equal size, recursively.

## Lower bound: two anchors and one sign

We prove the stronger bound
$$
T(F):=\max_{x\in F}|\{(y-x)_+:y\in F\}|\ \gg_d\ |F|^{\alpha_d}.
$$
Write $P(x;F)$ for the local count in this maximum. For $d=1$ the minimum point witnesses $T(F)=|F|$. Induct on $d$, and suppose $d\ge2$.

First find two fixed anchors $a,b\in F$, a set of coordinates $S\subseteq[d]$, and a set $G\subseteq F$ of size $\gg_d n$ such that all $y\in G$ satisfy
$$
a_i\le y_i\le b_i\quad(i\in S),\qquad
a_i\ge y_i\ge b_i\quad(i\notin S).
\tag{1}
$$
This suffices for $n$ larger than a fixed threshold depending on $d$; smaller sizes are covered by reducing the final constant. To see the claim, order $F$ arbitrarily and color each pair $u$ before $v$ by $\{i:u_i\le v_i\}$. Every $R$-subset contains a monochromatic triangle, where $R$ is the multicolor Ramsey number for triangles with $2^d$ colors. For $n\ge R$, counting $R$-subsets yields at least
$$
\binom nR\Big/\binom{n-3}{R-3}=\binom n3\Big/\binom R3
$$
monochromatic triangles. Fix their first and last points and their color in at most $2^d\binom n2$ ways. Some choice leaves $\gg_d n$ different middle points, giving (1).

Put $t=T(F)$, $m=|G|$. Let $C$ and $D$ be the projections of $G$ to $S$ and $S^c$, with respective sizes $p,q$. By (1), $(y-a)_+$ determines $y_S$ while $(y-b)_+$ determines $y_{S^c}$. Thus $p,q\le t$. If either block is empty then $m\le t$, which suffices. Otherwise put $r=|S|$, $s=d-r$.

View $G$ as a set of edges in $C\times D$, with $C_v=\{u:(u,v)\in G\}$. At least $m/2$ edges belong to fibers of size $|C_v|\ge m/(2q)$. For every such fiber, at least half the points $u$ satisfy
$$
P(u;C_v)\ \ge\ c_r\left(\frac{m}{4q}\right)^{\alpha_r},
$$
where $c_r$ is the induction constant. Otherwise induction on the subset of failing points would contradict monotonicity of $P$ under enlarging its second argument. Choose $u$ with a set $D'$ of at least $m/(4p)$ neighbors satisfying this bound. Choose $v'\in D'$ witnessing $T(D')\ge c_s |D'|^{\alpha_s}$. Then
$$
t\ \ge\ P((u,v');F)\
\ge\ T(D')\min_{v\in D'}P(u;C_v)
\ \gg_d\ (n/t)^{\alpha_r+\alpha_s}.
$$
Indeed, for each different second-block image $(v-v')_+$ take one representing $v\in D'$ and use every point of $C_v\times\{v\}$; different second-block images yield disjoint collections. Also $(u,v')\in G$. Rearranging gives the asserted lower bound by the minimum defining $\alpha_d$.

## Upper bound: a suspension with unequal components

We prove by induction the simultaneous existence, for every $n\ge1$, of an integer $n$-point set $F$ in dimension $d$ with
$$
|D(F)|\ll_d n^{\alpha_d},\qquad |F-F|\ll_d n.
\tag{2}
$$
An arithmetic progression works for $d=1$. Fix a minimizing split $r+s=d$, and write $\sigma=\alpha_r+\alpha_s>1$. Let
$$
m=\lceil n^{1/(1+\sigma)}\rceil,\qquad K=\lceil m^{\sigma-1}\rceil.
$$
Take sets $X\subset\mathbb Z^r$, $Y\subset\mathbb Z^s$ of size $m$ satisfying (2) in their respective dimensions. Let $R$ be a positive integer larger than both sup-norm diameters. Using all-ones vectors of the indicated lengths form
$$
F_0=\{(x+jR\mathbf 1_r,\ y-jR\mathbf 1_s):
x\in X,\ y\in Y,\ 0\le j<K,\ j\in\mathbb Z\}.
$$
The layers are disjoint already in the first block, so $|F_0|=Km^2\ge n$, and $Km^2\ll n$. Each signed layer gap contributes at most $|X-X||Y-Y|$ full differences, proving
$$
|F_0-F_0|\le(2K-1)|X-X||Y-Y|\ll_d n.
$$
For positive differences within a layer the two blocks give $D(X)\times D(Y)$ independently of the layer. For a positive layer gap the entire second block vanishes and only the translated first-block difference remains; for a negative gap the roles reverse. Therefore
$$
|D(F_0)|\le |D(X)||D(Y)|+(K-1)(|X-X|+|Y-Y|)
\ll_d m^\sigma\ll_d n^{\alpha_d}.
$$
Take any $n$ points of $F_0$ and translate to the nonnegative orthant. This proves (2). The arithmetic assertion follows by taking the coordinates as exponents of $d$ distinct primes. $\square$

The lower-bound constants here use a multicolor Ramsey number. No dimension-uniform estimate for Erdős's unrestricted cofactor problem is inferred from them.
