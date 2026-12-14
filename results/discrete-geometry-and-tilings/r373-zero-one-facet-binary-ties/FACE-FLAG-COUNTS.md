# Face and flag counts of binary polytopes

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

*Companion to [Counting facets by ties in binary encodings](PROOF.md).*

Let $C(n,j)$ count strict chains $S_0\subsetneq\cdots\subsetneq S_j$ of subsets of $[n]$. Equivalently these are words of length $n$ in $j+2$ labels, with $j$ designated labels required to appear. Thus
$$
 C(n,j)=n!\,[z^n] e^{2z}(e^z-1)^j.
 \tag{1}
$$
The labels record membership from the start, entry at one of the $j$ strict steps, or failure to enter at all. Write $f_j(P)$ for the number of $j$-dimensional faces, and $s_j(P)$ for the number of these that are simplices.

**Theorem.** Every full-dimensional $0/1$-polytope $P$ in dimension $n$ satisfies
$$
 f_j(P)\le C(n,j)\qquad(0\le j<n).
 \tag{2}
$$
For every sufficiently large $n$ there exists a **single** full-dimensional $0/1$-polytope $P_n$ with the following simultaneous bounds:
$$
 \begin{array}{ll}
 s_j(P_n)\ge C(n,j)\exp[-O((\log n)^2)] & (0\le j<n),\\[2mm]
 s_j(P_n)\ge C(n,j)\exp[-O(\log n\log\log n)] & (n/\log\log n\le j<n).
 \end{array}
 \tag{3}
$$
The constants are absolute. The same multiplicative bounds hold for counts of flags of nonempty proper faces, multiplying the comparison value $C(n,j)$ by the number of such flags of the given dimensions ending at a fixed $j$-simplex, where $j$ denotes the top dimension.

In particular if $T(n)$ is the maximum total number of nonempty proper faces in dimension $n$, then
$$
 \boxed{\ \log T(n)=\log(n!)-n\log(\log 2)+O(\log n\log\log n).\ }
 \tag{4}
$$
All logarithms are natural. The comparator (2) is the face count of the staircase triangulation of the cube, not an assertion that it is attained by a polytope in each dimension. We include its elementary proof for completeness. The lower estimate builds on the Hamming-layer construction of Castillo and Ferroni [1] and uses the hyperplane and transfer lemmas of the companion. For earlier upper bounds for lower-dimensional faces see Fleiner, Kaibel and Rote [2, Theorem 7(b)].

**Prior construction and scope.** The exponential base in (4) already follows by combining (2) with [Castillo and Ferroni, Theorem 3.1 and proof of Theorem 1.1](https://arxiv.org/pdf/2608.27247#page=6). In their notation each maximal chain of $[m]$ gives a simplicial facet containing the designated $V_m$ vertex at each element of the chain. Every strict subchain extends to such a maximal chain, and its designated vertices therefore form a simplex face, distinct for distinct subchains by projection. Pyramids preserve these faces, and $m=n-O(\log n)$, so their construction supplies at least $C(m,j)$ simplex faces for $j\le m$. For $j>m$, take each entire designated maximal chain together with enough additional vertices from its simplicial facet (extended by pyramid apices); projecting still recovers the maximal chain, giving at least $m!$ such faces. By the comparison in §4 and $C(n,j)\le n!\binom{n+1}{j+1}$ (extend chains to maximal ones), this already yields the **first** estimate in (3), its flag version, and (4) with error $O((\log n)^2)$. The quantitative improvement here is the **second** estimate in (3), simultaneously for all indicated dimensions and flags, and the smaller error in (4).

## 1. A counting upper bound

Triangulate $P$ using only its vertices, for instance by recursively coning from the first vertex in a fixed order over the facets avoiding it, with the induced order on each facet (the pulling triangulation). Extend to a triangulation $\mathcal T$ of the cube by inserting each missing cube vertex in turn and coning over the visible triangulated boundary. Each new cube vertex is outside the preceding hull since it is extreme in the cube. In this placing construction, cones over strictly visible facets fill the added region by following rays from the new vertex to their first contact with the old polytope, taking closures on the boundary; they agree on common faces. Thus the original triangulation is preserved.

Every $j$-face of $P$ contains a $j$-simplex of $\mathcal T$ in the induced triangulation, whose relative interior lies in that of the face, so different faces give different simplices. For a flag one can choose such simplices nested: from the smallest upward, extend the simplex already selected to a full simplex in the triangulation of the next face, which is pure. Each chosen simplex recovers its corresponding face of $P$ by relative interior. Thus flags inject into flags of simplices of $\mathcal T$ with the same dimensions.

For integers $t\ge1$ count lattice points of $[0,t]^n$ by the relative interiors of the dilated simplices in $\mathcal T$. For a $q$-simplex with vertices $v_0,\dots,v_q$, such a point has a unique expression
$$
 (x,t)=\sum_{i=0}^q (m_i+\gamma_i)(v_i,1),\qquad
 m_i\in\mathbb Z_{\ge0},\quad 0<\gamma_i\le1.
$$
There are finitely many choices of $(\gamma_i)$ making the sum of the fractional parts integral as a vector, since the columns are independent and the resulting vector lies in a bounded set. Each has integral height $a=\sum_i\gamma_i\in[1,q+1]$ and contributes
$$
 \binom{t-a+q}{q}=\sum_{j=0}^q\binom{q+1-a}{q-j}\binom{t-1}{j}
$$
points, with a binomial coefficient zero if its nonnegative top is below its bottom. This includes the case $t<a$. Coefficients in this last expansion are nonnegative, and the choice $\gamma_i=1$ for all $i$ contributes exactly $\binom{t-1}{q}$. Therefore the number of $j$-simplices of $\mathcal T$ is at most the coefficient of $\binom{t-1}{j}$ in the polynomial $(t+1)^n$.

That coefficient is $C(n,j)$: count words on $\{0,1,\ldots,t\}$ by the $j$ distinct internal letters used and allow both endpoints optionally. This proves (2) and its flag version.

## 2. An abundance of independent ties

We recall the notation of the companion, changing $k$ there to $c$ for the number of control coordinates. Take $D=\lceil C_0\log n\rceil$, $R=12$, $c=RD$, $d=c-1$, $r=c-2=d-1$, $m=n-c$. The constant $C_0$ may be increased by any fixed factor. Denote by $b$ the binary cost vector (each power $2^0,\ldots,2^{D-1}$ repeated $R$ times). There are $d$ transfers $t_i$ forming a basis of $b^\perp$, and a random ordinary transfer $\sum X_i t_i$ with the coefficient vector satisfying the Fourier inequality (1) of the companion in dimension $d$. Also available are $2d$ exceptional transfers $v_*$ of cost $b\cdot v_*=1$ such that for every unit $u\in b^\perp$, at least one satisfies
$$
 |u\cdot v_*|\ge 1/((R+1)\sqrt c).
 \tag{5}
$$

We need a high-probability version of the companion's random hyperplane lemma. The proof there already shows, for some absolute $\gamma>0$, that the probability that $r$ independent samples span a hyperplane of mass at least $e^{-\beta d}$ is $O(e^{-\gamma d})$, since the sparse-normal union bound and the swapping bound are both exponentially small. The probability of failing linear independence is exponentially small too. To verify this, consider any prefix of $s<r$ samples which are linearly independent and whose span has mass at least $e^{-\beta d}$. Conditional on this prefix, the remaining samples extend it to an independent list with probability at least $\prod_{h=2}^\infty(1-\rho^h)>0$ by the subspace bound of that proof. The resulting hyperplane would have mass at least $e^{-\beta d}$. Hence this prefix event has probability $O(e^{-\gamma d})$. On independent prefixes of smaller mass, the next sample spoils independence with probability at most $e^{-\beta d}$. Summing over $s=0,\ldots,r-1$ proves the assertion, decreasing the exponent if necessary.

Use independent ordinary transfers on the $m$ layers $1,\ldots,m$. Call a subset of $r$ layers good if their transfers are linearly independent and their span contains **none** of the transfers on the other ordinary layers. By the high-probability estimate and the union bound $m e^{-\beta d}$ for further samples, every designated subset is good with probability at least $1-n^{-4}$ for sufficiently large $C_0$.

For $r\le j\le n-2$, put $a=j-r$ (so $0\le a\le m$). Consider all pairs consisting of a strict chain $S_0\subsetneq\cdots\subsetneq S_a$ in $[m]$ and a choice of $r$ of its ordinary layers, meaning $r$ of the distinct nonzero cardinalities $|S_i|$. Ignore $j$ for which there are no pairs. In each family of pairs the expected **fraction** with bad choices is at most $n^{-4}$. The same holds for the family of all $r$-subsets of the $m$ ordinary layers. By Markov's inequality and a union bound, a single realization makes at least half the choices good in each family. Fix it.

For each good $r$-subset of all $m$ layers let $U$ be the span of its transfers, and take a unit $u\in b^\perp$ perpendicular to $U$. By (5), some one exceptional transfer works for at least a $1/(2d)$ fraction of these subsets. Assign this single exceptional transfer to layer zero. This modification from the companion ensures that the facets used below are simplices.

## 3. Exposing chains

As in the companion, assign to each layer $j'=0,\ldots,m$ a menu of two binary vectors of length $c$ with difference the assigned transfer, with lower nominal $b$-cost $4\cdot2^D+c^3(j')^2$. This is possible by the unused-coordinate calculation there. Define $P_n$ as the convex hull of all pairs $(\mathbf1_S,y)$ with $S\subseteq[m]$ and $y$ in the menu at cardinality $|S|$.

For any control normal $w$ with $\|w-b\|_2\le(R+1)\sqrt c$, the maximal menu costs $h_{j'}=\max_y w\cdot y$ form a strictly convex sequence: each differs from the nominal value by at most $(R+1)c+1$. Suppose a chain $S_0\subsetneq\cdots\subsetneq S_a$ is prescribed. Choose a permutation of the $m$ ordinary coordinates whose initial subsets include this entire chain. There is a strictly concave sequence $p_0,\ldots,p_m$ lying below $-h_{j'}$ at all unselected layers and equal to it at the selected layers. Indeed, interpolate $-h$ by chords between consecutive selected layers. The chords are strictly below $-h$ at interior integer points, and their slopes strictly decrease at junctions. Perturb each chord by a sufficiently small positive multiple of $(x-l)(u-x)$ on its interval $[l,u]$, retaining the strict inequalities and slope drops. Before the first selection and after the last, extend by sufficiently large positive and sufficiently large negative slopes, respectively, chosen strictly decreasing and preserving the strict inequalities. This also works for a single selected layer.

Use the successive differences $p_i-p_{i-1}$ as ordinary coefficients in the chosen order. The maximizing face for this functional together with $w$ has exactly the vertices indexed by the chain with maximizing menu options: on layer $i$ the unique best ordinary subset is the first $i$ coordinates, and the total value is $p_i-p_0+h_i$. All listed binary vectors are indeed vertices, since they are extreme points of the ambient cube.

For a good pair in §2 let $U,u$ be as above for its $r$ selected tied layers. Use $w=b+\varepsilon u$ for sufficiently small positive $\varepsilon$. The tied ordinary layers are exactly those designated, since $U=b^\perp\cap u^\perp$ and the subset was good. Layer zero is not tied because the exceptional transfer has cost one at $b$. Thus the face has $a+1+r$ vertices and dimension $a+r=j$: the successive projected chain differences have disjoint nonempty supports, and the $r$ ties give independent pure control differences. The face is a simplex. The chain and its double layers are recovered from its vertices, so distinct good pairs give distinct faces. Consequently whenever $a\ge r$,
$$
 s_j(P_n)\ge \tfrac12\,C(m,a)\binom{a}{r},\qquad a=j-r,\quad j\le n-2.
 \tag{6}
$$
There are at least $a$ nonzero layers on every such chain.

For $j=n-1$ use all layers and any of the $m!$ maximal chains. For each good choice with (5) holding for the fixed exceptional transfer, take $w=b-u/(u\cdot v_*)$. Layer zero now ties, giving a further independent control difference, and there are no other ties outside the prescribed $r$ ordinary layers. The resulting face is a simplex of dimension $m+r+1=n-1$, with a point strictly outside its supporting hyperplane supplied by a different ordinary singleton on layer one. Hence $P_n$ is full-dimensional and
$$
 s_{n-1}(P_n)\ge \frac1{4d}\,m!\binom mr .
 \tag{7}
$$
Finally, by taking a generic $w$ near $b$ so every menu of two distinct vectors has a unique maximizer, arbitrary chains give
$$
 s_j(P_n)\ge C(m,j)\qquad(0\le j\le m).
 \tag{8}
$$

## 4. Comparing counts

For $a\le N-1$ we have $C(N,a)\le O(N^3) C(N-1,a)$ uniformly. Indeed,
$$
 C(N,a)=(a+2)C(N-1,a)+a C(N-1,a-1)
$$
by the final letter (omit the second term at $a=0$). In a word of length $N-1\ge a$ with $a-1$ required labels one can change an optional or repeated letter into a new required label. An inverse is specified by a position and its old letter, giving $C(N-1,a-1)\le (N-1)(a+1)C(N-1,a)$. Thus (8) suffices for the first bound in (3) up to $j=m$.

For $1\le j\le N$, classifying by the positions of a particular required letter gives
$$
 C(N,j)=\sum_{l\ge1}\binom Nl C(N-l,j-1)
 \le N e^{N/(j+1)} C(N-1,j-1).
$$
Here arbitrary appending of $l-1$ letters gives $C(N-1,j-1)\ge (j+1)^{l-1}C(N-l,j-1)$. For $n/\log\log n\le j\le n-2$, apply this $r$ times and then use the preceding $O(N^3)$ estimate twice:
$$
 C(n,j)\le n^r\exp[O(r\log\log n)]\,O(n^6)\,C(m,j-r).
$$
Since $a=j-r\ge n/(2\log\log n)$, the factor $\binom ar\ge(a/r)^r$ in (6) absorbs $n^r$ up to $\exp[O(\log n\log\log n)]$. At $j=n-1$ we have $C(n,n-1)=n!(2+(n-1)/2)$ by (1), and (7) supplies the same comparison. These ranges overlap for large $n$. This proves (3). Below each counted simplex face all flags of the designated dimensions occur, yielding the flag assertion with the same ratios.

Summing (1) gives
$$
 \sum_{j=0}^n C(n,j)=n!\,[z^n]\frac{e^{2z}}{2-e^z}
 \sim \frac{2 n!}{(\log 2)^{n+1}}.
$$
The equivalence follows by subtracting $2/(\log 2-z)$, leaving a function analytic on a disk of radius strictly larger than $\log 2$. The term $C(n,n)=n!$ is negligible, and so are $j\le n/4$ in aggregate, by $C(n,j)\le(j+2)^n$ and Stirling's formula. Now (2) and the second bound of (3) give (4). $\square$

## Sources

1. F. Castillo and L. Ferroni, [*Almost factorial many facets for 0/1-polytopes*](https://arxiv.org/abs/2608.27247), 2026, for the Hamming-layer idea.
2. T. Fleiner, V. Kaibel and G. Rote, [*Upper bounds on the maximal number of facets of 0/1-polytopes*](https://doi.org/10.1006/eujc.1999.0326), European Journal of Combinatorics 21 (2000), 121–130.
