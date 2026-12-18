# The Matsui–Higashitani–Nagazawa–Ohsugi–Hibi root disk for complete multipartite graphs with small parts

Research manuscript. Independently checked internally; not externally refereed. This is a broad partial result, not the full conjecture.

**Theorem.** Let \(d\ge3\), \(G=K_{q_1,\ldots,q_s}\), \(\sum_iq_i=d\), and let
\[
 P_G=\operatorname{conv}\{e_i+e_j:\{i,j\}\in E(G)\}
\]
be its ordinary edge polytope. If every part has size at most \(d/16\), every root \(z\) of its Ehrhart polynomial satisfies \(|z+d/4|<d/4\). The same strict conclusion holds for the complete graph \(K_d\) for every \(d\ge4\). For \(K_3\) the roots are \(-1,-2\).

The small-part hypothesis allows any number of parts and unequal parts of sizes growing linearly with \(d\), for example \(K_{m,\ldots,m}\) with sixteen parts and arbitrary \(m\ge1\). The constant 16 is a convenient sufficient condition, not a sharp threshold.

**Exact original scope.** [Matsui, Higashitani, Nagazawa, Ohsugi and Hibi, J. Algebraic Combin. 34 (2011), 721–749, arXiv v2 Conjecture 1.4, pp. 8–9](https://arxiv.org/pdf/1003.5444#page=9), asks whether all roots for all complete multipartite \(G\) are in the *closed* disk \(|z+d/4|\le d/4\) or in \(\{-(d-1),\ldots,-1\}\). The paper proves the weaker vertical strip \(-d/2<\Re z<0\) for \(K_d\), \(d\ge4\) (Proposition 1.2), computationally checks the conjectured disk through \(d=22\), and treats complete bipartite graphs and \(K_{n,1,1}\) (Examples 1.6–1.7). [Ohsugi–Shibata, arXiv:1304.7587, intro and §§2–3](https://arxiv.org/pdf/1304.7587#page=2), credits Proposition 1.2 for the second hypersimplex and studies vertical-strip bounds for higher hypersimplices; it does not give the disk. Rank-two matroid Ehrhart positivity and second-hypersimplex \(h^*\)-real-rootedness, in [Ferroni–Jochemko–Schröter](https://arxiv.org/abs/2106.08183), concern different statements. The \(m\)-index of complete multipartite polytopes in [arXiv:2504.21395 §5.3](https://arxiv.org/pdf/2504.21395#page=8) is likewise distinct. Targeted primary searches and searches of Cinna Davis's and Kiwi's current research ledgers did not locate this disk regime. The separate symmetric-edge-polytope canonical-line conjecture, and general graph Ehrhart positivity, are not at issue here.

## 1. Counting defects of one part

Write \((x)_a=x(x+1)\cdots(x+a-1)\), and \(x^{\underline a}=x(x-1)\cdots(x-a+1)\), with empty products equal to one. Put
\[
 A(z)=\binom{2z+d-1}{d-1},\quad
 p_j(z)=\frac{(z+1)_{j-1}(z)_{d-j}}{(j-1)!(d-j)!},\quad
 f_q(z)=\sum_{j=1}^{q}p_j(z).
\]
Then the exact Ehrhart polynomial is
\[
 E_G(z)=A(z)-\sum_i f_{q_i}(z). \tag{2}
\]
This is Proposition 1.3 of the original paper; see also [Ohsugi–Hibi (2000)](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-44/issue-2/Compressed-polytopes-initial-ideals-and-complete-multipartite-graphs/10.1215/ijm/1255984847.pdf) for earlier complete-multipartite Ehrhart enumeration. For a direct proof, the polytope is given by \(x\ge0,\sum x_i=2\) and total mass at most one in each part: the vector of part masses is a convex combination of pairs of distinct unit vectors, and in each chosen part distribute its single coordinate with weights proportional to \(x_i\). For positive integer dilation \(t\), the unconstrained compositions are counted by \(A(t)\); at most one part can have mass \(>t\). Put the \(q\) labels of that part first in a total order. A composition violating its constraint has \((t+1)\)-st smallest label \(j\le q\), and the first \(t\) and last \(t-1\) entries of its sorted word count as \(p_j(t)\). This proves (2) by polynomial identity.

The one-part correction has the factorization
\[
 f_q(z)=\frac{z(z+1)_{d-q-1}}{(d-1)!}\,H_{d,q}(z),\qquad
 H_{d,q}(z)=\sum_{i=0}^{q-1}\binom{d-1}{i}
                 (z+1)_i(z+d-q)_{q-1-i}.
 \tag{3}
\]
This follows by a common factor in the summands \(p_{i+1}\). The polynomial \(H_{d,q}\) has degree \(q-1\) and positive leading coefficient. In addition,
\[
 f'_q(0)=\sum_{j=1}^q\frac1{d-j}\le\frac{q}{d-q}. \tag{4}
\]

## 2. A beta transform localizes the extra correction roots

For \(d\ge16q\) and \(q\ge2\), the \(q-1\) roots of \(H_{d,q}\) are \(-c_1,\ldots,-c_{q-1}\), with
\[
 i+\tfrac12<c_i<i+\tfrac32,\qquad 1\le i\le q-1. \tag{5}
\]
For the proof evaluate at \(z=-k-\tfrac12\), \(1\le k\le q\). Divide \(H_{d,q}(z)\) by the positive factor \((z+d-q)_{q-1}\). The resulting series is
\[
 \sum_{i=0}^{q-1}\frac{(z+1)_i}{i!}
        \frac{(d-1)^{\underline i}}{(d+z-2)^{\underline i}}
 =\mathbb E\, B_z(V^{-1}),\qquad
 B_z(x)=\sum_{i=0}^{q-1}\frac{(z+1)_i}{i!}x^i,
\]
where \(V\) is beta with parameters \(d+z-1\) and \(1-z\). The equality follows from the beta integral for \(\mathbb E V^{-i}\); both parameters are positive and \(d+z-1>q-1\). The finite identity \(\sum_{i=0}^a(x)_i/i!=(x+1)_a/a!\), applied after differentiation, gives
\[
 B_z(1)=\frac{(z+2)_{q-1}}{(q-1)!},\qquad
 \frac{B_z(1+y)}{B_z(1)}
 =\sum_{\ell=0}^{q-1}\binom{q-1}{\ell}
       \frac{z+1}{z+\ell+1}y^\ell.
\]
With \(y=(1-V)/V\), the same beta integral gives the positive moment
\[
 \mathbb E y^\ell=\frac{(1-z)_\ell}{(d+z-2)^{\underline\ell}}.
\]
Consequently, we only have to prove that the expectation of the displayed ratio is positive. Its constant term is one. The summands of length \(1\le\ell<k\) are positive, and the negative summands occur precisely when \(k\le\ell\le q-1\). If none occur (in particular \(k=q\)), we are done. Otherwise put
\[
 U_\ell=\binom{q-1}{\ell}\frac{(k+3/2)_\ell}{(d-k-5/2)^{\underline\ell}}.
\]
For \(k,\ell\le q-1\) each denominator factor is at least \(d-2q+1/2>14q\). Since \((k+3/2)_k\le(5k/2)^k\) and \(\binom{q-1}k\le(eq/k)^k\), \(U_k\le(5e/28)^k<2^{-k}\). For \(k\le\ell<q-1\), the exact ratio satisfies
\[
 \frac{U_{\ell+1}}{U_\ell}
 =\frac{q-1-\ell}{d-k-5/2-\ell}
        \frac{k+3/2+\ell}{\ell+1}
 \le\frac17.
\]
The multiplier \(\big|(z+1)/(z+\ell+1)\big|\) is at most \(2k-1\) for these negative summands. Their total magnitude is at most \((7/6)(2k-1)2^{-k}<1\): the expression \((2k-1)2^{-k}\) peaks at \(k=2\) and is at most \(3/4\). This proves the strict positive expectation. Thus the sign is that of \((z+2)_{q-1}\), namely \((-1)^{k-1}\). The \(q\) alternating signs supply \(q-1\) distinct roots, proving (5). When \(q=1\), \(H_{d,1}=1\) and no such bound on \(d\) is needed.

## 3. Cayley pairing on the entire disk exterior

Put \(D=d/2\), \(M=\lfloor(d-1)/2\rfloor\), and \(b=\lfloor d/2\rfloor\). Cancel the common factors \(\prod_{j=1}^M(z+j)\) in \(f_q/A\). The remaining denominator factors have root parameters \(\tfrac12,\tfrac32,\ldots,b-\tfrac12\) (a parameter \(a\) means the factor \(z+a\)). The numerator has \(z\), the \(q-1\) factors \(z+c_i\) of (5), and the high parameters \(M+1,\ldots,d-q-1\) by (3). Here \(q\le b\), \(d-q-1\ge M\), and the same lists hold for \(q=1,d\ge4\).

On \(|z+D/2|\ge D/2\) with \(z\ne -D\), make the substitution \(w=z/(z+D)\); then \(\Re w\ge0\), and a normalized factor \((z+c)/c\), \(c>0\), becomes \([1+(D/c-1)w]/(1-w)\). If real \(\alpha,\beta\) satisfy \(|\alpha|\le\beta\), then
\[
 |1+\alpha w|\le |1+\beta w|\quad(\Re w\ge0)
\]
by expanding the squared moduli. Thus the low numerator factors \(c_i\) pair with denominator parameters \(i+1/2\), because \(i+1/2<c_i<i+3/2<D\) here. Pair the high numerator parameters in increasing order with denominator parameters \(b-\tfrac12,\ldots,q+\tfrac12\) in decreasing order. For even \(d=2m\), the pair is \(c=m+j,\ a=m-\tfrac12-j\); for odd \(d=2m+1\), it is \(c=m+1+j,\ a=m-\tfrac12-j\); in both cases \(D-c\le0\) and \(c-D\le D-a\), with \(c>a\). Therefore \(|D/c-1|\le D/a-1\) also for these pairs.

It remains to pair the factor \(z\) with the normalized denominator \((z+1/2)/(1/2)\). This contributes
\[
 \left|\frac{D w}{1+(2D-1)w}\right|
 \le \frac{D}{2D-1}.
\]
After these pairings the constant multiplier is exactly \(f_q'(0)\), since \(A(0)=1\) and all factors except \(z\) are normalized to one at zero. Hence on the entire disk exterior, also at \(-D\) by continuity,
\[
 \left|\frac{f_q(z)}{A(z)}\right|
 \le \frac{D}{2D-1}f_q'(0)
 \le \frac{D}{2D-1}\frac{q}{d-q}<\frac qd. \tag{6}
\]
The last inequality is \(d^2<2(d-1)(d-q)\), valid for \(d\ge16q\), and also for \(q=1,d\ge4\). No root of \(A\) is on the exterior since all its roots are \(-j/2\), \(1\le j\le d-1\). Summing (6) over the parts gives a strict total ratio below \(\sum_iq_i/d=1\). By (2) no exterior point is a root, which proves the theorem. Finally \(P_{K_3}\) is the lattice triangle with polynomial \(\binom{z+2}{2}\).

The proof does not decide partitions with one or several larger parts. In particular it does not resolve the original conjecture just by considering an increasing number of vertices, and no new entry is attributed to a numerical check.
