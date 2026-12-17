# The complete exponential face profile for nearly cubical central sections

Companion to *An exponential-in-excess face bound for central cube sections*. The full proof passed an independent adversarial audit; priority remains provisional. Write \(f_j(P)\) for the number of \(j\)-faces, including \(f_d(P)=1\), and \(\mathcal F_P(t)=\sum_{j=0}^d f_j(P)t^j\).

**Theorem.** For every fixed \(t>0\) there is a constant \(C_t<\infty\) such that every \(d\)-dimensional central section \(P\) of the \(m\)-cube, \(m=d+k\), satisfies
\[
          (2+t)^d e^{-C_t k}\ \le\ \mathcal F_P(t)
                      \ \le\ (2+t)^d e^{C_t k}.                  \tag{1}
\]
Moreover, for every sequence of such sections with \(d\to\infty\), \(k=o(d)\), and \(0\le j\le d\), \(j/d\to p\in[0,1]\), one has
\[
       \frac{\log f_j(P)}d\ \longrightarrow\
       H(p)+(1-p)\log 2,\qquad
       H(p)=-p\log p-(1-p)\log(1-p).                             \tag{2}
\]
Use \(0\log0=0\). Thus every individual face dimension has the same exponential growth as the \(d\)-cube, without a genericity assumption and including nonsimple slices. The statement also applies to centrally symmetric polytopes with \(d+o(d)\) facet pairs and, by polarity and symmetry of the appropriate dimension profile, gives the dual profile when the pair bound is on vertices: for proper face dimension \(j/d\to p\), use \(H(p)+p\log 2\) in the vertex-pair version. This is not a termwise nonasymptotic lower bound by the cube's face vector.

## 1. Biased reserve and exact face-dimension bookkeeping

Use the row-orthonormal normalized \(A\), cube pattern \(\sigma\), and set \(I\) of reserved free coordinates from the total-face paper. Fix a bias \(p\in(0,1)\): the desired independent probabilities of \(0,+1,-1\) are \(p,(1-p)/2,(1-p)/2\). Choose each coordinate into \(I\) independently with probability \(q=p/2\). Conditional on nonreservation take fair signs \(X_i,Y_i\) with \(\Pr(Y_i\ne X_i)=(1-p)/(1-q)\), independently over coordinates, and put \(\sigma_i=(X_i-Y_i)/2\). On \(I\) put \(\sigma_i=0\). This gives exactly the desired independent marginal ternary law before any conditioning.

The geometric reserve proof in §§2–3 of the total-face paper uses \(q\) only in \(\Pr\{\det M_I\ge q^k/2\}\ge q^k/2\), from Cauchy–Binet, and in the resulting cover bound \(N\le (3\sqrt2/2)(Cq^{-1/2})^k\). It gives, for every such good fixed \(I\), a partition of the \(\sqrt{2k}\) ball into \(N\) cells, each inside a translate of \((3/4)(Z_I\cap\sqrt{k}B_2^k)\). Each Rademacher sum \(S(X)=\sum_{i\notin I}a_iX_i\) has at least \(1/2\) mass in this ball. The correlation of \(X,Y\) is \(\theta=1-2(1-p)/(1-q)\in(-1,1)\). If \(\theta\ge0\), use \(Y\) directly; if \(\theta<0\), use \(-Y\) at correlation \(-\theta\) and reflect its sign-cube preimage of a cell. In both cases the two testing sets have the same uniform measure \(u\). Reverse Bonami–Beckner at correlation \(|\theta|\) gives simultaneous probability at least \(u^{2/(1-|\theta|)}\), using the two-function exponents \(1-|\theta|\) (ordinary independence if \(\theta=0\)). Sum over the disjoint same-cell events and use Jensen's inequality as in the total-face proof. Thus for constants \(b_p>0,C_p<\infty\) there is probability at least \(b_p e^{-C_pk}\) of feasibility **with the free columns spanning rank \(k\)**: the good reserve \(I\) already spans, and the same-cell half-difference lies in the interior of its zonotope. All constants can be chosen uniformly for \(p\) in a compact subinterval of \((0,1)\).

For clarity, cube patterns with a feasible relative-interior witness are in bijection with nonempty faces of the section. Given a relative-interior point of a face, any active coordinate equality holds on the entire face, by extending a short segment backwards within the face. Conversely, if \(y\in P\) satisfies all active equalities of that point \(x\), then for sufficiently small \(\epsilon>0\) the point \(x+\epsilon(x-y)\) lies in \(P\): all other inequalities are strict at \(x\). The segment property of a face then forces \(y\) into the same face. This also shows that inclusion of section faces reverses inclusion of their signed active sets. With free set \(J\), the face dimension is exactly \(|J|-\operatorname{rank}A_J\): solve the fixed-coordinate affine equations and use strict slack locally on the free coordinates at the witness. In particular a successful spanning outcome has dimension \(|J|-k\), and every \(j\)-face has between \(j\) and \(j+k\) free coordinates.

Put \(p=t/(2+t)\). Each cube pattern has biased probability \(t^{|J|}/(2+t)^m\). Summing the contributions of the successful spanning patterns therefore gives
\[
        \mathcal F_P(t)\ge t^{-k}(2+t)^m b_p e^{-C_p k}.
\]
As nonempty faces of a Cartesian product are products and dimensions add, \(\mathcal F_{P^r}(t)=\mathcal F_P(t)^r\); apply the estimate to \(P^r\) and let \(r\to\infty\) to remove \(b_p\). The upper bound follows by summing \(t^{\dim G}\le \max(1,t^{-k})\,t^{|J(G)|}\) over distinct patterns. Increasing \(C_t\) if necessary proves (1), with the cube case \(k=0\) immediate.

## 2. Passing from the biased count to a single face dimension

For a fixed \(p\in(0,1)\), under the biased law \(|J|\) is \(\mathrm{Bin}(m,p)\). Take \(w=B_p\sqrt{m(k+1)}\) with \(B_p\) large enough that by Hoeffding's inequality the probability \(\Pr\{||J|-pm|>w\}\le 2\exp(-2w^2/m)\) is at most \(\tfrac12 b_p e^{-C_pk}\). For \(k=o(d)\) we have \(w=o(d)\). In the window, each pattern's probability is at most
\[
    \exp\big(-m[H(p)+(1-p)\log 2]+O_p(w)\big)
\]
by its product formula. Thus there are at least
\(\exp(d[H(p)+(1-p)\log 2]-o(d))\) successful distinct faces, all of dimension \(|J|-k=pd+o(d)\) uniformly over the window.

For each such face select a comparable face of dimension exactly the target \(j=pd+o(d)\), using any maximal flag containing it. Fix a target face \(Q\). Any source mapping to it has a comparable signed active set, differing in at most \(k+|\dim G-j|=o(d)\) coordinates, by §1. If \(G\supset Q\), its active set is a subset of the target's with signs inherited. If \(G\subset Q\), it adds active coordinates with at most two signs apiece. The number of sources for \(Q\) is at most \(2\sum_{r\le o(d)}\binom mr 2^r=\exp(o(d))\), since \(m=d+o(d)\); the upper cutoff means a uniform \(o(d)\) bound over the chosen window and sequence. This proves the lower limit in (2) for interior \(p\). The direct upper count
\[
                     f_j(P)\le\sum_{r=j}^{j+k}\binom mr 2^{m-r} \tag{3}
\]
from distinct free-coordinate patterns proves the matching upper limit, by the binomial entropy bound.

For \(p=0\), take an arbitrary small fixed \(p'\in(0,1/2)\), count the successful faces at dimensions \(p'd+o(d)\) as above, and move them **down** to the target level \(j=o(d)\). The active set of each source is a subset of its target's, with signs uniquely inherited. The number of deleted target active coordinates is at most \(p'd+o(d)\), so a fixed target has at most \(\sum_{r\le p'd+o(d)}\binom mr=\exp(dH(p')+o(d))\) source faces. The lower limit is therefore at least \((1-p')\log 2\); let \(p'\downarrow0\) to match (3). For \(p=1\), (3) gives upper exponent zero and there is always a \(j\)-face. The cube \(k=0\) fits either bound, and can be handled directly in mixed sequences.

This is a deterministic application of the same reverse-noise and volumetric reserve argument, not an expectation over random sections. The exact simple/simplicial and Hanner-class prior results discussed in the main manuscript are not claimed as new. Prior exact face-by-face results for regular cube sections and simple/simplicial centrally symmetric polytopes include [Bárány–Lovász](https://www.renyi.hu/~barany/cikkek/10.pdf) and [Stanley](https://klein.mit.edu/~rstan/pubs/pubfiles/74.pdf). [Lonke's random section estimates](https://doi.org/10.1007/PL00009493) and [Donoho–Tanner's projected cross-polytope results](https://arxiv.org/abs/math/0607364) concern random orientations. None of these assumptions is imposed here.
