# Superexponential spanning-tree spectra at every growing regular degree up to half the order

Research manuscript, with an independent mathematical read and exact finite replays. Neither the leading coefficient nor the fixed-degree problem is claimed here.

Let $A_{n,d}$ denote the set of numbers of spanning trees of connected simple $d$-regular graphs on $n$ vertices. All logarithms are natural.

**Theorem.** Uniformly for $nd$ even, $0\le d<n$, and $h=\min\{d,n-1-d\}\to\infty$,
\[
 \log |A_{n,d}|\ \ge\ \frac{n}{9}\log h-O(n\log\log h).
\]
All the graphs giving this bound can be chosen on the same labeled vertex set. They agree outside the edges of three paths on a fixed subset of vertices: only the order along those paths varies. For $d\le(n-1)/2$ the paths are added to a fixed graph; for larger $d$ they are deleted from one.

Thus $\log|A_{n,d}|=\Theta(n\log d)$ for every $d\to\infty$ with $d\le n/2$, since choosing a parent at every non-root vertex gives at most $d^{n-1}$ spanning trees. In particular the same order as the unrestricted spectrum, $\Theta(n\log n)$, occurs at every fixed density strictly between zero and one, subject to parity. We do not determine the leading constant or prove a matching order near the complete graph when $h=n^{o(1)}$.

## Background

[Sedláček (1969)](https://dml.cz/bitstream/handle/10338.dmlcz/117654/CasPestMat_094-1969-2_10.pdf) and [Sedláček (1970)](https://dml.cz/bitstream/handle/10338.dmlcz/108329/CasPestMat_095-1970-4_12.pdf) study regular spectra. [Alon, Bucić and Gishboliner](https://arxiv.org/pdf/2503.23648) establish exponential growth at each fixed degree at least three; a $2^{\Omega(n/k)}$ scale appears in their proof on p. 6. That bound is not the $\exp(\Omega(n\log k))$ result for growing $k$ proved here. [Jain](https://arxiv.org/pdf/2605.25088) proves the unrestricted $\exp(\Theta(n\log n))$ theorem using two continuant factors of a Laplacian cofactor and a divisor estimate. We adapt that encoding; the ordinary diagonal encoding by vertex degrees is unavailable here. The issue addressed is the growth rate **uniformly as the regular degree grows**. This is not a claim that Sedláček posed this precise uniform asymptotic or that the fixed-degree problem was still open.

The construction first encodes a word by eigenvalue pairs of two cubelike graphs. Walsh sign couplings turn them into distinct rational diagonal entries on a path, even though the whole graph is regular. Two zero-sum coordinates in each triple give distinct boundary conditions, allowing the word to be read from two integer factors of the spanning-tree count. The remaining degree deficits are filled without disturbing these coordinates.

## 1. A large alphabet

Set $m$ equal to the largest power of two no greater than $h/(\log h)^2$; let $X$ be the elementary abelian 2-group of order $m$. Write $B_{ux}=(-1)^{u\cdot x}$ for the Walsh matrix in binary coordinates. For $j=1,2$ choose a subset $S_j\subseteq X\setminus\{0\}$ and let $C_j$ be the adjacency matrix on $X$ with $x,y$ adjacent if $x+y\in S_j$. Its eigenvalues on the Walsh rows are
\[
 \lambda_{j,u}=\sum_{x\in S_j} B_{ux}.
\]
The sets can be chosen so that, writing $L(u)=\{\lambda_{1,u},\lambda_{2,u}\}$ as an unordered pair with repetitions and $a_\ell=|\{u:L(u)=\ell\}|$,
\[
 \sum_{\ell}a_\ell^2=O(m),\qquad
 |\{u:\max_j|\lambda_{j,u}|>\sqrt{m\log h}\}|=O(m/\log h).
\]

Indeed, include each nonzero element independently with probability $1/2$, independently for the two sets. For distinct $u,v$ the difference $\lambda_{j,u}-\lambda_{j,v}$ is twice a signed sum of $m/2$ independent Bernoulli variables. After changing signs by complementing some variables, the maximal atom is $O(m^{-1/2})$ by the central binomial bound. Independence gives $O(1/m)$ for equality of the two ordered pairs. The expected sum of squared ordered multiplicities is $O(m)$; forgetting order at most doubles that sum. For $u\ne0$ the mean of $\lambda_{j,u}$ is $-1/2$ and the variance is $(m-1)/4$. Markov's inequality for the square, with $u=0$ counted separately, gives the second bound in expectation. The two displayed bounds hold simultaneously for some choice, by Markov's inequality with sufficiently large constants.

Call a label good if both eigenvalues obey the displayed cutoff. In each block of $m$ slots, put the labels of $X$ bijectively in the slots. Fix the positions of all bad labels and also fix the first and last labels of the block. Permute the other labels. There are at least
\[
 \exp(m\log m-O(m))
\]
different words of unordered pairs: the number $g$ of movable labels is $m-O(m/\log h)-O(1)$, and there are at least $g!/\prod a_\ell!$ words. Here $\sum a_\ell\log a_\ell\le m\log(\sum a_\ell^2/m)=O(m)$ by Jensen's inequality. Select one assignment for each word.

## 2. The part of the graph carrying the word

We construct a connected $h$-regular graph $R$. If $d=h$ we use $G=R$; otherwise $G=\overline R$, which is connected since then $d\ge n/2$. The evenness of $nh$ follows from that of $nd$.

Let $s$ be the least integer at least $30n/h$ congruent to $n$ modulo 3. There are $s$ spare vertices and $N=(n-s)/3$ ordered triples. Put
\[
 k=\left\lfloor\frac{N-3}{3m}\right\rfloor,\qquad M=km.
\]
As $h\to\infty$, $s=o(n)$, $m=o(h)$, and $M=n/9-O(n/h+m+1)$. For each of $k$ blocks take three lists of $m$ triples each: primary triples $P_u$ and two lists of auxiliary triples $Q_{j,x}$, indexed by $X$. Indexing by block is suppressed. Also reserve three marker triples $a,b,c$; leftover triples have no edges at this stage.

A **positive** link between triples is the matching of equal coordinates. A **negative** link is the complement of this matching inside $K_{3,3}$. These give adjacency $+1,-1$ respectively on a common zero-sum coordinate in the triples.

* For each block, link $P_u$ to $Q_{j,x}$ with sign $B_{ux}$. In list $j$ connect auxiliary triples by positive links along the edges of $C_j$.
* Arrange the $M$ primary triples in block order, with their internal order chosen independently as in Section 1. Add positive links between successive triples. These are the only variable edges. They form three vertex-disjoint paths. Let $V$ be the fixed last triple.
* Around $V,a,b,c,V$ add positive links except that the last link matches coordinates by the transposition $(12)$.

No two instructions conflict. Every triple $i$ has the same degree $e_i$ at all its vertices, independent of the word. Indeed each link adds one or two neighbors per vertex, and the only varying incidences are the path edges, whose ends are held fixed. In particular $e_i\le4m+3$. There are no edges yet involving the spare vertices.

## 3. Completing to exact regularity

We add only complete joins of two triples, joins from one spare to all three vertices of a triple, and edges between spares. The additions are the same for all words.

Choose the unique $r\in\{6,8,10\}$ congruent to $h$ modulo 3. On the $s\ge60$ spares take the circulant with neighbors at distances $1,\ldots,r/2$. Add $j\in\{0,1,2\}$ disjoint copies of $K_4$ on sets independent in this circulant, using the first $4j$ terms of $0,6,12,\ldots,42$ in groups of four. Thus every spare has internal degree $r$ or $r+3$. The number of spare-to-triple joins required is
\[
 Z=s(h-r)/3-4j .
\]
Choose $j$ so that $Z\equiv\sum_{i=1}^N(h-e_i)\pmod3$. This is possible since $-4$ is invertible modulo 3.

For each triple choose a number $z_i\equiv h-e_i\pmod3$ of spare neighbors so that $\sum_i z_i=Z$ and $|z_i-Z/N|\le5$. To see this, start from the residues in $\{0,1,2\}$, then distribute the required number of increments of 3 as evenly as possible. Since $Z/N=sh/(n-s)+o(1)$ is bounded, at least $29$ and at most $0.55s$ for all sufficiently large $h$, this gives $0\le z_i\le s$ and $z_i=O(1)$. Assign each triple $z_i$ successive spares in one cyclic round-robin list, continuing from where the previous triple stopped. The column totals differ by at most one, so by ordering the spares appropriately they are exactly $(h-r)/3$ for internal degree $r$ and $(h-r)/3-1$ for internal degree $r+3$.

The required numbers of complete triple-to-triple joins are now
\[
 f_i=(h-e_i-z_i)/3=h/3-O(m+1).
\]
They sum to an even number: the total degree deficit over actual vertices is $9\sum_i f_i$, and $nh$ is even. Form the allowed graph $J$ on triples by forbidding every pair used by a fixed link, every pair of primary triples in the same or neighboring blocks, and every other pair that could support a path edge. Each triple has $O(m+1)$ forbidden partners, so $\delta(J)\ge N-b$ with $b=O(m+1)$. A connected $f$-factor exists by the lemma below. Put a complete join on each edge of that factor. This yields the asserted simple $h$-regular $R$, connected because complete joins along a connected factor connect all triple vertices and every spare has positive attachment count.

**Dense completion lemma.** Suppose $p\to\infty$, $p\le0.55N$, $b=o(p)$, $\delta(J)\ge N-b$, and integers $f_i\in[p-b,p+b]$ have even sum. Then $J$ has a connected $f$-factor for all sufficiently large $p$.

For completeness apply [Tutte's factor theorem, Theorem C](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3785657C35F370E32E5AEAFC3D1B84CE/S0008414X00023774a.pdf/div-class-title-a-short-proof-of-the-factor-theorem-for-finite-graphs-div.pdf#page=2). For disjoint sets $S,T$ of sizes $u,v$, the left side of the criterion is at least
\[
 \sum_{i\in S} f_i+\sum_{i\in T}(\deg_{J-S}(i)-f_i)
 \ \ge\ u(p-b)+v(N-u-p-2b).
\]
It must dominate the number of components of $J-(S\cup T)$ whose sum of prescribed degrees plus number of edges to $T$ is odd. If $u\le N-p-2b-1$, this bound is at least $u+v$. When $N-u-v>2b$ the remaining graph is connected (any two vertices have a common neighbor), and if $u=v=0$ the parity count vanishes. When $N-u-v\le2b$, $u+v$ dominates the entire number of remaining vertices. Otherwise $u>N-p-2b-1$. In this last case if $N-u-p-2b\ge0$, the contribution $u(p-b)$ alone exceeds $N$ for large $p$. If it is negative, substituting $v=N-u$ gives the lower bound
\[
 N(p-b)-(N-u)(2p+b)+(N-u)^2
 \ \ge\ N(p-b)-(p+b/2)^2>N
\]
for large $p$. This proves existence. If the factor is disconnected, choose a nonbridge edge $xy$ in one component, possible since minimum factor degree is at least two. A second component contains an edge $zw$ whose two endpoints are allowed neighbors of both $x$ and $y$: discarding at most $2b$ vertices leaves an edge because its original minimum degree exceeds $2b$. Replace $xy,zw$ by $xz,yw$. As $xy$ was not a bridge, even if $zw$ was one the two original components merge. Iteration proves the lemma. Apply it with $p=h/3$ and enlarge $b=O(m+1)$ as needed; $p/N=h/(n-s)\le0.55$ for large $h$.

## 4. Integral factors and rational digits

Delete a spare row and column of the Laplacian of $G$. The resulting cofactor has determinant $\tau(G)$ by the matrix-tree theorem. Take the two mutually orthogonal vectors $z_+=(1,1,-2)^\top$ and $z_-=(1,-1,0)^\top$. For each sign $\sigma$ take the subspace vanishing on spares and equal to an arbitrary multiple of $z_\sigma$ on each triple. Both spaces are invariant under the cofactor. A complete join to another triple, or a join to a spare, contributes zero adjacency on them. Signed links act by the stated signs, and the closing transposition acts by $\sigma$. For the complement case use $L(\overline R)=nI-\mathbf1\mathbf1^\top-L(R)$ on the full space, whose all-ones term vanishes here. Restricting after deleting a spare coordinate does not change these actions.

Write $(q,\eta)=(h,-1)$ for $G=R$ and $(q,\eta)=(n-h,+1)$ otherwise. Each restricted matrix has diagonal $q$ and off-diagonal terms $\eta$ times the corresponding adjacency on the zero-sum coordinate. Leftover unused triples give separate scalar factors $q$. The two determinants $F_+,F_-$ after dropping these scalar blocks are positive integers. Their product divides $\tau(G)$: the remaining orthogonal complement is invariant by symmetry and has an integral matrix in the basis of triple indicators and remaining spare unit vectors, since integer vectors constant on triples have integer coordinates there. The separate zero-sum blocks have integer entries as well. This is a similarity, not a claim of a unimodular change of basis.

Each auxiliary block is $qI+\eta C_j$, positive definite because $q\ge h\gg m$. Its coupling to the ordered primaries is $\eta B$ with rows permuted by the word. Since $BB^\top=mI$ and the rows diagonalize $C_j$, eliminating both auxiliary lists by Schur complements contributes the fixed determinant multiplier
\[
 D=\bigl(\det(qI+\eta C_1)\det(qI+\eta C_2)\bigr)^k
\]
and leaves a tridiagonal path with off-diagonal $\eta$ and diagonal entries
\[
 x(u)=q-\frac{m}{q+\eta\lambda_{1,u}}-\frac{m}{q+\eta\lambda_{2,u}}
\]
in the prescribed word order. The marker triples are still present.

Write $K_{-1}=0,K_0=1$ and $K_i=x_iK_{i-1}-K_{i-2}$ for the rational principal path determinants. The marker matrix $J_0$ has diagonal $q$, consecutive off-diagonal $\eta$, other entries zero. It couples to the last path position by $w_\sigma=\eta(1,0,\sigma)^\top$. With $D_0=\det J_0$ and $\beta_\sigma=w_\sigma^\top\operatorname{adj}(J_0)w_\sigma$, a second Schur complement gives
\[
 F_\sigma=D(D_0K_M-\beta_\sigma K_{M-1}).
\]
Since $\operatorname{adj}(J_0)_{13}=\eta^2=1$, $\beta_+-\beta_-=4$. Thus $K_{M-1}=(F_--F_+)/(4D)$ and $K_M=(F_+/D+\beta_+ K_{M-1})/D_0$. No divisibility of rational path determinants is used.

## 5. Exact decoding

For every label, including the fixed bad ones, $|\lambda_{j,u}|\le m$. Hence $x(u)=q-2m/q+O(m^2/q^2)$ and $q-1/2<x(u)\le q$ for large $h$. Writing $y_i=K_i/K_{i-1}$, induction gives $q-1\le y_i\le q$ and
\[
 y_1=x_1,\qquad y_i=x_i-1/y_{i-1}\quad(i\ge2).
\]
Across all words and all indices, every $y_i$ lies within $O(m^2/q^2+1/q)$ of $q-2m/q$. Thus the total variation of the possible corrections $1/y_{i-1}$ at any fixed step $i\ge2$ is
\[
 O(m^2/q^4+1/q^3)=o(m/q^3),
\]
uniformly even when $q$ is much larger than $h$.

In contrast, good unordered pairs give distinct digits separated by at least $c m/q^3$ with an absolute $c>0$. Indeed, for a pair $\{\lambda,\mu\}$ write $S=\lambda+\mu$, $P=\lambda\mu$. The sum of reciprocals in the digit formula, before multiplication by $m$, is
\[
 \frac{2q+\eta S}{q^2+\eta q S+P}
 =\frac2q-\frac{\eta S}{q^2}+O(m\log h/q^3).
\]
If the integer sums differ, the separation of these reciprocals is at least $1/(2q^2)$, since $m\log h=o(q)$. If the sums agree but the pairs differ, their integer products differ by at least one. The exact fraction then gives separation at least $c/q^3$, since its common numerator is at least $q$ and both denominators are at most $2q^2$.

Consequently $y_i$ determines the good unordered pair in its position: the ranges of the correction are too small for distinct pairs to coincide. At fixed slots the label is already known. For $i\ge2$ recover $y_{i-1}=1/(x_i-y_i)$ and continue backwards. This proves that the ordered pair of integer factors recovers the entire word.

## 6. Counting

There are at least $\exp(M\log m-O(M))$ words. For any fixed tree number $T\le n^{n-2}$ there are at most $\operatorname{div}(T)^2$ ordered pairs $F_+,F_-$, where $\operatorname{div}$ counts positive divisors. This is $\exp(O(n))$ uniformly: primes up to $\sqrt n$ contribute at most $(1+n\log_2 n)^{\sqrt n}$ to the divisor count, and larger primes have total exponent at most $2n$, hence contribute at most $2^{2n}$. Finally $\log m=\log h-O(\log\log h)$ and $M=n/9-O(n/h+m+1)$. Dividing the word count by the fiber bound proves the theorem.

## Reproducibility

Run `python3 check-regular.py` with NumPy, SciPy and SymPy installed. The optimizer supplies candidate degree completions only; the script checks the selected allowed edges, connectivity, and degrees exactly. It computes integer cofactors by modular determinant and exact CRT, checks the divisibility and separation conditions, and decodes both restricted factors. The replay uses smaller explicit parameters; the asymptotic proof is symbolic.
