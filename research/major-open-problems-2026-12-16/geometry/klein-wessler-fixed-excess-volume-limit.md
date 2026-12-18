# Fixed-excess largest small polytopes: an exact cloning law and an asymptotic volume limit

For \(d\ge2\), let \(V(d,m)\) be the supremum \(d\)-volume of a \(d\)-polytope of diameter at most \(1\) with \(m\) vertices. One can equivalently take at most \(m\) vertices: first shrink a contender slightly, then add vertices successively an arbitrarily small distance outside the relative interior of a facet, preserving all existing vertices and diameter at most \(1\); continuity and a final diameter normalization give the same supremum. For a fixed integer \(k\ge1\), define
\[
 R_{d,k}=\frac{d!\,2^{d/2}V(d,d+k)}{(d+k)^{k/2}}.
\]
Then
\[
 \lim_{d\to\infty}R_{d,k}=C_k:=\sup_{d\ge2}R_{d,k}\in(0,\infty).
                                                               \tag{1}
\]
Thus the fixed-excess maximum has a genuine leading coefficient at the scale \(2^{-d/2}(d+k)^{k/2}/d!\). In particular the normalization in the original published question gives
\[
 d\frac{V(d,d+k)}{V(d-k+1,d-k+2)}
 =(2^{-(k-1)/2}C_k+o(1))\,d^{(3-k)/2},                         \tag{2}
\]
so the displayed limit asked for is zero for **every** \(k>3\). For \(k=3\) a positive limit is proved, but its numerical value and the finite-dimensional maximizers are not identified.

**Primary scope.** [Klein–Wessler, *The largest small polytopes*, preprint §5 (JCTA 102 (2003), 401–409, as *The largest small n-dimensional polytope with n+3 vertices*)](https://arxiv.org/pdf/math/0212262#page=8) explicitly ask for the limit in (2) for \(k>3\), extending Graham's 1975 diameter-volume problem. Their [2005 corrigendum](https://doi.org/10.1016/j.jcta.2005.06.001) corrects the \(d+2\) answer to the balanced two-simplex construction of [Kind–Kleinschmidt (1976)](https://doi.org/10.1016/0097-3165(76)90056-X) and withdraws their \(d+3\) maximization beyond \(d=3\). Compare [Fejes Tóth's survey, arXiv:2202.09920, p.3](https://arxiv.org/pdf/2202.09920#page=3). The literature on maximum-volume orthogonal projections of a regular simplex or polytopes inscribed in a prescribed sphere does not solve the diameter-volume problem, in which the comparison metric can vary with the affine realization. For example [Filliman 1990](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Filliman3.pdf) gives exterior-algebra and Gale formulas for volume, while [Horváth–Lángi 2016](https://math.bme.hu/~ghorvath/inscribedpoly_ddim_4.pdf) treat the unit-sphere problem, not unit diameter. Targeted searches found no exact cloning limit or prior determination of the §5 limits.

## 1. Dimension-free bound by a single Gram determinant

Given \(m=d+k\) vertices \(p_i\), translate them to have \(\sum p_i=0\). Put \(A=[(p_i,1)]_{i=1}^m\), a matrix of \(d+1\) rows, and \(G=\sum_ip_ip_i^{\mathsf T}\). A triangulation of \(P=\operatorname{conv}\{p_i\}\) with existing vertices (e.g. pulling) gives a sum of distinct absolute maximal minors of \(A\) for \(d!|P|\). Therefore
\[
 (d!|P|)^2\le {m\choose k-1}\sum_{|I|=d+1}\det(A_I)^2
 ={m\choose k-1}m\det G.                                      \tag{3}
\]
The last equality is Cauchy–Binet and the zero-centroid block diagonalization. On the other hand,
\[
 \operatorname{tr}G=\frac1m\sum_{i<j}\|p_i-p_j\|^2
 \le\frac{m-1}{2},\qquad
 \det G\le\left(\frac{m-1}{2d}\right)^d.
\]
It follows that
\[
 R_{d,k}\le
 \left(\frac{\binom{d+k}{k-1}}{(d+k)^{k-1}}\right)^{1/2}
 \left(1+\frac{k-1}{d}\right)^{d/2}
 \le\frac{e^{(k-1)/2}}{\sqrt{(k-1)!}}.                         \tag{4}
\]

## 2. Exact cloning law by gauge slices

Start with \(d\)-dimensional \(P=\operatorname{conv}\{p_1,\dots,p_m\}\) of diameter at most \(1\). Choose integers \(b_i\ge1\), put \(B=\max_i b_i\), \(M=\sum_i b_i\), \(D=d+\sum_i(b_i-1)\), and enlarge the Euclidean space by mutually orthogonal blocks \(U_i\), orthogonal to the original space, of dimensions \(e_i=b_i-1\). In \(U_i\) let \(S_i=\operatorname{conv}\{u_{ij}:1\le j\le b_i\}\) be the centered regular simplex of edge length 1 (the singleton at 0 in dimension zero). Define
\[
 Q=\operatorname{conv}\{B^{-1/2}p_i+u_{ij}:1\le i\le m,\ 1\le j\le b_i\}.
\]
The \(D\)-dimensional spanning assertion follows by taking differences within each block and averaging each block back to its center. For \(b_i>1\) each associated vertex is exposed by an internal block direction, since the maximum on that regular simplex can be made uniquely positive and all other blocks have value 0. For \(b_i=1\), a base functional exposing \(p_i\) exposes the associated vertex. Thus there are exactly \(M\) vertices whenever the original \(p_i\) are vertices. Within a nontrivial cluster distances are 1. Between clusters, the squared distance is
\[
 B^{-1}\|p_i-p_j\|^2+\frac{1-b_i^{-1}}2+\frac{1-b_j^{-1}}2\le1.
                                                               \tag{5}
\]
In particular \(M-D=m-d\), preserving excess.

The exact volume calculation works for arbitrary full-dimensional convex \(S_i\subset U_i\) containing 0 in their interior; their regularity is used only in (5) and the final substitution. For fixed \(z=(z_i)\) in orthogonal internal coordinates let \(r_i=\gamma_{S_i}(z_i)\) be the gauge, putting \(r_i=0\) in dimension zero. A convex representation of a point of \(Q\) allocates mass \(\lambda_i\) to cluster \(i\), so \(z_i\in\lambda_i S_i\) and \(\sum_i\lambda_i=1\). Conversely any such allocation gives a point in \(Q\), with base component \(B^{-1/2}\sum_i\lambda_i p_i\). Hence the exact base section at \(z\), with \(R=\sum_i r_i\le1\), is
\[
 B^{-1/2}\left[\sum_i r_i p_i+(1-R)P\right].
\]
It is empty for \(R>1\). Integrating its volume, the pushforward of Lebesgue measure under each gauge has density \(e_i |S_i| r_i^{e_i-1}\,dr_i\) when \(e_i>0\) since the gauge sublevels are dilates; a zero-dimensional block contributes a unit mass at zero. The Dirichlet integral of \((1-\sum r_i)^d\) on the radial simplex gives
\[
 |Q|=B^{-d/2}|P|\frac{d!}{D!}\prod_i(e_i!\,|S_i|).
\]
For unit-edge regular \(S_i\), \(e_i!|S_i|=2^{-e_i/2}\sqrt{b_i}\), by the difference Gram matrix with diagonal 1 and off-diagonal \(1/2\); the same formula is 1 for \(b_i=1\). Consequently the exact cloning identity is
\[
 \boxed{ D!\,2^{D/2}|Q|=d!\,2^{d/2}|P|\cdot
             B^{-d/2}\sqrt{\prod_i b_i}. }                    \tag{6}
\]
Equal replication \(b_i=b\) preserves the normalized value *exactly*: the factor on the right is \(b^{(m-d)/2}=b^{k/2}\).

## 3. Existence of a leading coefficient in all dimensions

Hold \(d,m=d+k\) and an arbitrary seed \(P\) fixed. For every large target \(D\), write \(M=D+k\) as the sum of \(m\) nearly equal positive integers \(b_i\), differing by at most one. Set \(b=M/m\). Then \(B/b\to1\) and \(b_i/b\to1\) for each of the finitely many seed indices; hence
\[
 \frac{B^{-d/2}\sqrt{\prod_i b_i}}{(M/m)^{k/2}}
 =\left(\frac bB\right)^{d/2}
    \prod_i\left(\frac{b_i}{b}\right)^{1/2}\longrightarrow1.
\]
The cloned \(Q\) is an eligible \(D\)-dimensional competitor, so its normalized values in (6) show
\(\liminf_{D\to\infty}R_{D,k}\ge d!2^{d/2}|P|/m^{k/2}\).
Take the supremum over all seeds and all \(d\); finiteness follows from (4) and positivity from any nondegenerate seed, e.g. a suitable polygon. This proves (1). The regular unit-edge simplex gives \(V(j,j+1)=\sqrt{j+1}/(j!2^{j/2})\), which inserted into (1) gives (2).

The limiting constants \(C_1=1\), \(C_2=1/2\) also follow from the classical exact simplex and \(d+2\) cases. In contrast a regular diameter-one pentagon as the seed gives
\[
 C_3\ge\frac{1}{2\sqrt5\,\sin(2\pi/5)}>3^{-3/2}.                \tag{7}
\]
Indeed its area is \(5/[8\sin(2\pi/5)]\). The right side of (7) is the asymptotically best coefficient among orthogonal free sums of three simplex factors with a common center in each simplex: for subspace dimensions \(e_i\), \(b_i=e_i+1\), \(\sum b_i=D+3\), the same gauge integral with zero-dimensional base bounds \(D!2^{D/2}|Q|\le\sqrt{b_1b_2b_3}\), using the diameter-one regular simplex bound in each factor, sharp for regular factors. AM–GM gives the stated coefficient and balanced dimensions attain it. Thus the classical balanced-three-simplex free sum is not generally diameter-optimal when \(d+3\) vertices are allowed, even at the leading asymptotic scale. This does not contradict the fixed-circumradius problem, whose feasible class and normalization differ.
