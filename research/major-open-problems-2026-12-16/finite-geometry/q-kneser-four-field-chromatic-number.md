# The middle-dimensional \(q\)-Kneser conjecture over the four-element field

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

**Theorem.** For every \(k\ge1\), the graph on the \(k\)-subspaces of \(\mathbb F_4^{\,2k}\), with distinct vertices adjacent exactly when their intersection is zero, has chromatic number \(4^k+4^{k-1}\).

This settles the \(q=4\) case of the [Blokhuis–Brouwer–Szőnyi conjecture, online 2011, §4](https://link.springer.com/content/pdf/10.1007/s10623-011-9513-1.pdf#page=5). Their paper already covers \(k\le3\), and [Ihringer, 2019 / arXiv v4 2020](https://arxiv.org/pdf/1806.00279), covers all \(q\ge5\), leaving \(q=2,3,4\) in this dimension. The argument below covers every new rank \(k\ge4\) without family enumeration. It does not settle the \(q=2,3\) cases. The key improvements to the prior mechanism are exact affine graph fibres, an at-most-one-heavy-hyperplane exclusion, and an incidence count charging each simple color directly.

## 1. Notation and the point projection

Keep \(q=4\). Use Gaussian binomials \({a\brack b}_q\) and set
\[
p_j={j\brack1}_q,\quad
A={2k-1\brack k-1}_q,\quad
C={2k-2\brack k-2}_q,\quad
B=p_k C,\quad
N={2k\brack k}_q=(q^k+1)A .
\]
Here \(A\) is the size of a point-pencil or hyperplane-pencil. We call an intersecting family nontrivial when it is contained in neither kind of pencil. We prove its size is less than \(cB\), where \(c=11/8\) if \(k=4\) and \(c=4/3\) if \(k\ge5\).

Let \(\mathcal Y\) be an intersecting family, \(d(P)\) the number of its members on a point \(P\), and \(d(H)\) the number contained in a hyperplane \(H\). For distinct points \(P,Q\), let \(\ell=P+Q\) be their two-dimensional span. Pass to \(\mathbb F_q^{2k}/\ell\) with the shadows of sets containing \(P\) but not \(\ell\), and those containing \(Q\) but not \(\ell\). These are cross-intersecting \((k-1)\)-space families: an original intersection vector cannot lie in \(\ell\), since the two intersections with \(\ell\) are distinct points. The fibre over any shadow has size at most **\(q^{k-1}\)**. Indeed already in its fixed \((k+1)\)-space preimage, quotient by \(P\) and count complements to the remaining line \(\ell/P\); the lift is exactly the graph of an arbitrary map from a \((k-1)\)-space to this line.

For two cross-intersecting families of \((k-1)\)-spaces in dimension \(2k-2\), the product bound is \({2k-3\brack k-2}_q^2\) (Tokushige, as cited with the exact parameters in [Ihringer, Theorem 3.1](https://arxiv.org/pdf/1806.00279#page=4); also [Suda–Tanaka](https://arxiv.org/abs/1304.5466)). Since at most \(C\) members contain \(\ell\), this gives
\[
(d(P)-C)_+(d(Q)-C)_+
\ \le\ \left(q^{k-1}{2k-3\brack k-2}_q\right)^2
\ \le\ q^2 C^2 .                                                     \tag{1}
\]
For the last inequality use \(q^{k-1}{2k-3\brack k-2}_q/C=q^{k-1}(q^k-1)/(q^{2k-2}-1)\le q\). By annihilator duality the same bound holds for the masses of two distinct hyperplanes. In particular at most one hyperplane has mass greater than \(5C\).

Assume henceforth \(y:=|\mathcal Y|\ge cB\) and that \(\mathcal Y\) is nontrivial. If \(P\) has maximum point mass, there is \(T\in\mathcal Y\) avoiding \(P\), and some point \(Q\subset T\) has degree at least \(y/p_k\ge cC\) since all members meet \(T\). Therefore (1) gives
\[
d(P)\le D C,\qquad D=1+\frac{16}{c-1}\le49,                           \tag{2}
\]
and the dual bound holds for every hyperplane. For a \((k-1)\)-space \(R\), put \(r=p_{k-1}\ge21\). The sum of the masses of its points is at most \(5rC\). If all are at most \(5C\) this is immediate. If the largest normalized mass is \(u>5\), (1) bounds each other by \(1+16/(u-1)\). The convex function \(u+(r-1)(1+16/(u-1))\) on \([5,49]\) is at most \(5r\) at both endpoints: at \(5\) it equals \(5r\), and at \(49\) it is \(49+(4/3)(r-1)\le5r\). Thus
\[
\sum_{P\subset R}d(P)\le5r C .                                       \tag{3}
\]
As \(y\ge c(4r+1)C>5rC\), no \((k-1)\)-space meets all members. Also any fixed \((k-1)\)-space lies in at most \(p_k\) members of \(\mathcal Y\): take a member disjoint from it, and each containing member must be its span with a point in that disjoint member.

## 2. The rich subspace avoids the heavy hyperplane

If the unique hyperplane \(H_*\) of mass greater than \(5C\) exists, discard its contained members and call the resulting family \(\mathcal Y'\); otherwise put \(\mathcal Y'=\mathcal Y\). Set \(z=|\mathcal Y'|\ge y-DC\).

We use the two standard simultaneous spectra in the Grassmann scheme (e.g. [Ihringer, equations (1)–(2)](https://arxiv.org/pdf/1806.00279#page=4)). Here \(A_i\) is the matrix joining two spaces of intersection dimension \(k-i\), and the eigenspaces are indexed \(j=0,\ldots,k\), with \(j=0\) constant. For \(A_k\) the eigenvalue at \(j\) is \((-1)^j q^{k(k-j)+\binom j2}\); its most negative eigenvalue is at \(1\), and the next is at \(3\). For \(A_1\) it is \(q^j p_{k-j}p_{k-j+1}-p_k\), hence at least \(-p_k\) and exactly \(q p_k p_{k-1}-p_k\) at \(1\). Let \(\rho=\|E_1\chi_{\mathcal Y'}\|^2/z\) be the fraction of squared norm in component 1. Since \(\mathcal Y'\) is independent for \(A_k\), its zero quadratic form, separating the constant and component 1 and using the eigenvalue at 3 on the remainder, gives
\[
\rho\ \ge\ \frac{(q^k+\delta)z/N-\delta}{1-\delta}
\ \ge\ \frac{q^k z/N-\delta}{1-\delta},
\qquad \delta=q^{-2k+3}.                                             \tag{4}
\]
The \(A_1\) quadratic form in turn shows that the mean number of \(A_1\)-neighbors within \(\mathcal Y'\) is at least \(-p_k+q p_k p_{k-1}\rho\), after dropping the positive contribution above \(-p_k\) on constants.

We have \(\rho>(1+2/p_{k-1})/4\) in both ranges. If \(k\ge5\), then \(p_k\ge341\), \(z/B\ge4/3-49/341>7/6\), \(q^k/(q^k+1)>63/64\), and
\[
B/A=\frac{(1-q^{-k})(1-q^{1-k})}{(q-1)(1-q^{1-2k})}>21/64.
\]
Even subtracting \(1/1024\) in the numerator of (4) gives a lower bound above \(1/3>(1+2/85)/4\). If \(k=4\), then \(p_k=85\), \(p_{k-1}=21\), \(D=131/3\), and \(z/C\ge1757/24\). The exact lower bound in (4) is at least
\[
\frac{(256/257)(1757/24)(63/16383)-1/1024}{1-1/1024}
> \frac{23}{84}=\frac{1+2/p_{k-1}}4 .
\]
Thus some \(S\in\mathcal Y'\) has more than \(p_k p_{k-1}+p_k\) neighbors in this family. If \(H_*\) exists, then \(S\cap H_*\) is the only \((k-1)\)-space of \(S\) contained in \(H_*\), and contributes at most \(p_k\) neighbors by the final observation of §1. Averaging over the other \((k-1)\)-spaces of \(S\) produces an \(R\) contained in more than \(p_{k-1}\) members of \(\mathcal Y\), with \(R\not\subset H_*\) when \(H_*\) exists.

Choose \(T\in\mathcal Y\) disjoint from \(R\), and let \(H=R+T\), a hyperplane of mass at most \(5C\) since \(H\ne H_*\). All members containing \(R\) are in \(H\): a containing member is \(R\) plus a point of \(T\), as above. Any \(W\in\mathcal Y\) outside \(H\) meets \(R\); otherwise each member containing \(R\) must be \(R\) plus a point in \(W\cap H\), allowing only \(p_{k-1}\), a contradiction. Therefore (3) bounds the whole family by \(5(p_{k-1}+1)C\), strictly less than \(c p_k C\) in both cases (\(p_{k-1}=21\) in rank four, \(p_{k-1}\ge85\) otherwise). This proves the asserted stability bound.

## 3. Coloring

For reference, an explicit \(q^k+q^{k-1}\) cover uses a \((k+1)\)-space \(T\) and a \(k\)-space \(K_0\subset T\). Use point colors for points of \(T\setminus K_0\) and hyperplane colors for hyperplanes containing \(K_0\) but not \(T\). Every \(k\)-space \(W\) meets \(T\); if \(W\cap T\subseteq K_0\), then \(W+K_0\) is proper and does not contain \(T\), and can be extended to a hyperplane not containing \(T\). A cover by independent sets gives a proper coloring.

Conversely suppose fewer colors suffice. Extend every class that is contained in a point-pencil or a hyperplane-pencil to one such full pencil, and remove duplicates from these extended colors. Write \(h=q^k+q^{k-1}-\varepsilon\) for the number of distinct simple pencils, with \(\varepsilon>0\). Let \(f\) be a bound on the size of an exceptional (nontrivial) color class. At most \(\varepsilon-1\) such classes exist, so the number \(b\) of vertices uncolored by the simple pencils is \(b<\varepsilon f\). Let \(a\) be the number of uniquely simply colored vertices. Counting memberships in the \(h\) pencils, each of size \(A\), gives \(a\ge 2N-2b-hA\).

Use the Blokhuis–Brouwer–Szőnyi §4 count of \(A_1\)-edges from uniquely simply colored to uncolored vertices. For completeness: if \(W\) is uniquely colored by a point \(P\), examine neighbors with shared \((k-1)\)-space \(R\subset W\) avoiding \(P\). There are \(q^{k-1}\) choices of \(R\) and \(p_{k+1}-1\) neighbors for each. Another selected point color contributes at most one neighbor per \(R\). A selected hyperplane can contribute only at the common \(R=W\cap H\) (if this avoids \(P\)), with at most \(p_k\) neighbors. Each further hyperplane contributing at the same \(R\) adds at most \(p_k-p_{k-1}=q^{k-1}\), since it shares \(p_{k-1}\) extensions there with the first hyperplane. Thus at most \((h-1)q^{k-1}+q^{k-1}p_{k-1}\) of the examined neighbors lie in simple pencils, and at least \(\varepsilon q^{k-1}\) are uncolored. Duality handles a uniquely colored hyperplane vertex.

In the reverse direction a sharper bound than the ordinary \(A_1\)-valency is useful: for an uncolored vertex \(U\), each point pencil contributes at most \(p_k\) of its uniquely simply colored neighbors, one per \(R\subset U\) of dimension \(k-1\); each hyperplane pencil contributes at most \(p_k\), all at \(R=U\cap H\). Therefore
\[
(2N-2b-hA)\varepsilon q^{k-1}\le b\,h\,p_k .
\]
Substitute \(b<\varepsilon f\), \(N=(q^k+1)A\), \(h=q^k+q^{k-1}-\varepsilon\) and weaken \(h\) on the right to \(q^k+q^{k-1}\). We obtain
\[
(q^k-q^{k-1})A q^{k-1}-f(q^k+q^{k-1})p_k
< \varepsilon(2f-A) q^{k-1}.                                        \tag{5}
\]
The stability bound allows \(f=cB\). For \(k\ge5\), \(f/A<4/9<9/20\); for \(k=4\), \(f/A=(11/8)(5355/16383)<9/20\). But
\[
\frac{(q^k-q^{k-1})q^{k-1}}{(q^k+q^{k-1})p_k}
> \frac{(q-1)^2}{q(q+1)}=\frac9{20}.
\]
Thus the left side of (5) is strictly positive and the right side negative, proving the lower bound.

The prior \(q\ge5\) result, small ranks, and neighboring flag-Kneser graph results do not contain this \(q=4\), all-rank case. A targeted search including published follow-ups, solved-conjectures and Left to Solve located no exact overlap. The proof gives no cancellation estimate strong enough here for the genuinely different \(q=2,3\) color-cover problems.
