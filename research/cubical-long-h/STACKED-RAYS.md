# Dominant cubical g-coordinates with a regular stacked filling

Research draft. Proposed proof, pending external review.

**Theorem.** Fix $D\ge 2k$ and $k\ge2$. For every integer $N>D$ there is a convex cubical $D$-polytope $P_N$ with both properties:

* its $(k-1)$-skeleton is isomorphic to that of the $N$-cube;
* it has a regular subdivision into combinatorial cubes, not subdividing its boundary, whose interior faces all have dimension at least $D-k$.

Consequently it is cubical $k$-stacked and, as $N\to\infty$,
$$
 g^c_i(P_N)\sim 2^N\frac{N^{i-1}}{(i-1)!}\quad(1\le i\le k),
 \qquad
 g^c_i(P_N)=0\quad(k<i\le\lfloor D/2\rfloor).
$$
In particular it is not $(k-1)$-stacked for all sufficiently large $N$.

This answers [Adin–Kalmanovich–Nevo, Question 20, §7.1](https://arxiv.org/pdf/1801.00163#page=14) affirmatively for the whole requested range $2\le k\le\lfloor D/2\rfloor-1$. Dominance alone is already known from their work; the additional condition here is **stackedness**. The argument is a short combination of two prior constructions, not a new projection or lifting technique. In particular the seed and the dimension-raising operation below are both classical.

## 1. Start in dimension $2k$

Set $n=N-(D-2k)>2k$. Use the neighborly cubical $2k$-polytope obtained by projecting a deformed $n$-cube, with its regular cubical filling. This is the even-dimensional case of [Joswig–Ziegler, Proposition 21 and its proof, pp. 18–19](https://arxiv.org/pdf/math/9812033#page=18). The filling is the projected upper hull. It has no interior face of dimension less than $k$.

Here are details to ensure the required projection properties. Use a deformed $n$-cube $C$ and a linear projection $\pi$ to $2k$ dimensions strictly preserving every face of dimension at most $k-1$, as in [Sanyal–Ziegler, proof of Theorem 3.2, p. 8](https://arxiv.org/pdf/0710.2162#page=8). Strict preservation means the image is a face of the same dimension and its full inverse image in $C$ is the given face. We may take $\pi$ generic subject to this condition. Indeed, strict preservation is open: the image directions of the face stay independent, and a supporting functional exposing exactly that face can be adjusted continuously to annihilate those directions, retaining the strict inequalities at all remaining vertices. Take also a generic extra height $u$ so that on the direction space of every face of $C$, the ranks of $\pi$ and $(\pi,u)$ are the minima of its dimension with $2k$ and $2k+1$, respectively. These are finitely many open dense requirements.

Every proper face of $P=\pi C$ lifts to an exposed face of $C$ of that same dimension, by the rank condition, and $\pi$ is injective on the lifted face. In particular the boundary is cubical, with exactly the claimed skeleton. The function
$$
 h(x)=\max\{u(y): y\in C,\ \pi y=x\}
$$
is concave and piecewise affine on $P$. Each full-dimensional domain of affinity comes from a nonvertical upper facet of $(\pi,u)C$. Its full lift in $C$ has dimension exactly $2k$, again by the rank conditions. The domain is thus affinely isomorphic to that face and is a combinatorial cube. These domains and their faces form a regular subdivision $B$. There is no boundary subdivision: on each facet of $P$ the fiber consists of a single point varying affinely, so $h$ is affine there and the lifted facet is a single face of the upper hull. Every face of $B$ of dimension at most $k-1$ is the projection of a face of $C$ of that dimension, hence lies in $\partial P$ by strict preservation. This gives the seed with all required properties.

## 2. Raise the dimension while keeping $k$ fixed

Use [Schwartz–Ziegler, Construction 2, pp. 10–11](https://arxiv.org/pdf/math/0310269#page=10), the **lifted prism**. Suppose a cubical $d$-polytope $P$ with $d\ge 2k$ has such a filling $B$, with concave piecewise affine function $h$ whose maximal domains are the top cells. Add a constant to make $h>0$. Form
$$
 P'=\{(x,t):x\in P,\ -h(x)\le t\le h(x)\}.
$$
This is convex, being defined by the old side inequalities and the two sets of affine upper bounds on $t$ and $-t$. Over each top cell $F$ of $B$ take the identical construction restricted to $x\in F$. This cell is a combinatorial prism over $F$: its roof and floor are disjoint affine copies of $F$ and every vertical side is over a facet of $F$. More explicitly, the face correspondence follows by taking tight sets of the inequalities of $F$ and optionally one of $t=\pm h(x)$, never both by positivity. Thus the cells are cubes and form a cubical subdivision $B'$ combinatorially equal to $B\times[0,1]$. It is regular, induced by the concave function $h'(x,t)=h(x)$ with precisely these maximal domains.

The top and bottom copies of the cells $F$ are genuine facets of $P'$: each is exposed by its roof or floor equation, since $F$ is a full maximal domain of the corresponding supporting affine function. The remaining facets are over the old facets of $P$, each a single combinatorial prism over a cube since $B$ does not subdivide the boundary. This exhausts the inequalities, and $B'$ does not subdivide the new boundary.

Only prisms over interior faces of $B$ are interior faces of $B'$, so they have dimension at least $(d+1)-k$. Finally, every face through dimension $k-1$ in $B$ is a boundary face since $d-k\ge k$. In $B'$ the faces through that dimension therefore form precisely the $(k-1)$-skeleton of the prism over the old boundary, and they too are on the boundary. If the old skeleton agreed through that dimension with the $m$-cube, the new one agrees with the $(m+1)$-cube. Iterating $D-2k$ times proves both assertions of the theorem.

## 3. Dominance

Use the standard short and long polynomials on the boundary:
$$
 s(t)=\sum_{j=0}^{D-1}2^j f_j t^j(1-t)^{D-1-j},\qquad
 c_0=2^{D-1},\quad c_{i+1}=s_i-c_i,\quad g^c_i=c_i-c_{i-1}.
$$
For $j\le k-1$ one has $2^j f_j=2^N\binom Nj$. For each fixed $i\le k-1$,
$$
 s_i=2^N[t^i] (1-t)^{D-1-N}=2^N\binom{N-D+i}{i}.
$$
The recursion immediately gives the stated asymptotics up to $k$; in particular $g^c_1=2^N-2^D$.

Vanishing above $k$ is the standard implication from cubical stackedness, [Babson–Billera–Chan, proof of Proposition 5.5](https://doi.org/10.1007/BF02773804), as recorded by [Adin–Kalmanovich–Nevo, §6](https://arxiv.org/pdf/1801.00163#page=11). For completeness, let $S(t)=\sum_{j=0}^D2^j f_j(B)t^j(1-t)^{D-j}$ for the final filling $B$. The same sum on interior faces equals $t^D S(1/t)$ by face incidence: the alternating sum $\sum_{G\supseteq F}(-1)^{D-\dim G}$ is $1$ for an interior face and $0$ for a boundary face by its link, and a $j$-cube has $2^{j-p}\binom jp$ faces of dimension $p$. Hence $\deg S\le k$ and
$$
 (1-t)s(t)=S(t)-t^D S(1/t).
$$
The Euler characteristic of the ball gives $S(-1)=2^D$. Therefore
$$
 (1-t)c(t)=
 \frac{2^{D-1}(1-t)(1+t^{D+1})+t S(t)-t^{D+1}S(1/t)}{1+t}.
$$
Here $(1+t)c(t)=2^{D-1}(1+t^{D+1})+t s(t)$ by the boundary Euler relation. The low numerator $2^{D-1}(1-t)+tS(t)$ is divisible by $1+t$ with quotient of degree at most $k$. The remaining terms start in degree $D+1-k>\lfloor D/2\rfloor$, giving the vanishing. This also rules out $(k-1)$-stackedness when $g^c_k>0$.
