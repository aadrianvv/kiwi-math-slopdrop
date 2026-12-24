# Dense orbital chromatic roots for even automorphisms

Proposed proof, not externally refereed. **The real orbital chromatic roots of simple \(2\)-connected graphs with a chosen acting subgroup of even vertex permutations are dense in \([1,\infty)\).** This answers [Cameron–Kayibi, BCC 21.12(2) (2007)](https://webspace.maths.qmul.ac.uk/p.j.cameron/pjcatbcc.html), including the explicit \(2\)-connected formulation in [Cameron's Old Problem 59(2)](https://cameroncounts.github.io/web/QM/oldprob.html). We fill the missing gap by a stronger and sharp result for a concrete family: with the two-vertex side fixed pointwise, simple \(K_{2,p}\) with prime \(p\) and an even affine group have roots dense in \([1,3/2]\); no graph \(K_{2,n}\) with such a pointwise-fixed two-vertex side and an even group has a root above \(3/2\). Above that range the full theorem uses the classical ordinary density, not a bipartite construction. [Cameron–Kayibi 2007, §2.2](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/orbitalroots.pdf#page=5) used cyclic groups on the larger side to find individual roots in the gap. The separate bounded-largest-root clause 21.12(1) was already answered negatively by [Kim–Mun–Omar 2014](https://doi.org/10.37236/4412); it is not a novelty claim here.

## 1. The even affine cycle count

Let \(k\) be even and let \(p\equiv1\pmod{k}\) be prime with \(d=(p-1)/k\ge2\). Take \(H\le\mathbb F_p^\times\) of order \(d\), and let \(G\) consist of the \(p d\) maps \(u\mapsto a u+b\) for \(a\in H,b\in\mathbb F_p\), acting on the \(p\)-side of \(K_{2,p}\) and fixing the other two vertices. The identity has \(p\) cycles, a nonidentity translation has one cycle, and a nontranslation with multiplier of order \(e>1\) has one fixed point and \((p-1)/e\) more cycles. The last assertion follows by translating its unique fixed point to zero. Every cycle count is odd, because \((p-1)/e=k(d/e)\) is even. Since \(p\) is odd, all these permutations are even, including after the two fixed vertices are added.

Write \(C(y)=|G|^{-1}\sum_{g\in G}y^{\#\mathrm{cycles}(g)}\) for the cycle polynomial on the \(p\)-side. For \(y>0\),
\[
 C(y)=\frac{(p-1)y}{p d}\,B_p(y),\qquad
 B_p(y)=1+\frac{y^{p-1}}{p-1}+\frac{p}{p-1}
     \sum_{\substack{e\mid d\\ e>1}}\varphi(e)y^{(p-1)/e}.
\tag{1}
\]
Here for each multiplier there are \(p\) choices of translation, and there are \(\varphi(e)\) multipliers of order \(e\). The polynomial \(C\) is odd. At an integer number \(x\) of colors, classify the two fixed vertices by whether they receive the same or two distinct colors. Burnside's lemma on the \(p\)-side then gives the polynomial identity
\[
 {\rm OP}_{K_{2,p},G}(x)=x C(x-1)+x(x-1)C(x-2).
\tag{2}
\]
For \(x=1+t\), \(0<t<1\), (2) has the sign of
\[
 B_p(t)-(1-t)B_p(1-t).
\tag{3}
\]
Indeed the removed factor is \(x t(p-1)/(p d)>0\).

## 2. Prescribing the limiting root, and sharpness in the bipartite family

Fix \(0<t_0<1/2\), and choose \(a=-\log(1-t_0)>0\). As \(k\to\infty\) through even integers, choose \(p\equiv1\pmod k\) in \([e^{ak},2e^{ak}]\). The [Siegel–Walfisz prime-number theorem in progressions](https://kskedlaya.org/ant/chapter-11.html) gives such a prime for every sufficiently large \(k\): the modulus is \(O(\log X)\) for \(X=e^{ak}\), the main term for \([X,2X]\) is of order \(X/(\varphi(k)\log X)\), and a uniform \(O(X/(\log X)^4)\) error is smaller. In particular \(\log d=ak+o(k)\).

For fixed \(0<y<1\), the sum in (1) is at most \(d y^k\), by \((p-1)/e\ge k\) and \(\sum_{e\mid d}\varphi(e)=d\). Its top-order divisor contributes \(\varphi(d)y^k\). Using \(\varphi(d)=d^{1-o(1)}\), we obtain
\[
 B_p(y)\longrightarrow
 \begin{cases}
 1&y<e^{-a},\\
 +\infty&y>e^{-a}.
 \end{cases}
\tag{4}
\]
For the elementary totient estimate, fix \(\epsilon>0\); for every sufficiently large prime \(q\), \(1-1/q\ge q^{-\epsilon}\), so \(\prod_{q\mid d}(1-1/q)\ge c_\epsilon d^{-\epsilon}\) after absorbing small primes.

Choose arbitrary \(0<t_-<t_0<t_+<1/2\) close to \(t_0\). Both \(t_-,t_+\) are below \(e^{-a}=1-t_0>1/2\), whereas \(1-t_-\) is above and \(1-t_+\) is below that threshold. Thus (3) is negative at \(t_-\) and positive at \(t_+\) for sufficiently large \(k\). By continuity there is a root in \((1+t_-,1+t_+)\). This proves density through \((1,3/2)\) and both endpoints by limits. The graphs \(K_{2,p}\) are simple and \(2\)-connected.

For sharpness, the identity (2) holds for any subgroup fixing the two distinguished vertices of \(K_{2,n}\) pointwise. With an even group all cycle counts on the \(n\)-side have the same parity as \(n\). If \(n\) is even, both terms of (2) are nonnegative and the first is positive for \(x>1\). If \(n\) is odd and \(1/2\le t=x-1<1\), then \(C(t)\ge C(1-t)>0\) from its nonnegative coefficients, so \(C(t)-t C(1-t)>0\). For \(x\ge2\) the first term is positive and the second nonnegative regardless of parity. This proves the claimed upper limit for this particular family, including no root exactly at \(3/2\).

## 3. Completion of the original interval

[Thomassen (1997)](https://doi.org/10.1017/S0963548397003131) proved that ordinary chromatic roots are dense in \([32/27,\infty)\). For a root strictly larger than 1, a \(2\)-connected block can be used: chromatic polynomials multiply over components, and under a one-vertex sum they multiply after dividing by \(x\), so at least one block has the root. Isolated vertices and single edges cannot give such a root. Taking the trivial (even) group on that simple \(2\)-connected block makes its orbital polynomial its ordinary polynomial. Since \(32/27<3/2\), this and §2 give the entire interval asked for.

Priority screen: targeted searches found the 2007 isolated-gap examples and the classical ordinary-density input, but no earlier affine density argument or literal closure of the even \(2\)-connected gap. No direct match was found in the comparison repository. This is separate from the companion theorem about orbital **flow** roots, which does not imply the parity restriction here.
