# Sharp-order discrete slicing for centered bodies without symmetry

Research draft, December 18, 2026.

**Theorem.** Let \(K\subset\mathbb R^n\) be a convex body with centroid zero, \(\Lambda\) a full lattice, and suppose \(K\cap\Lambda\) spans \(\mathbb R^n\). Write \(v=(\operatorname{vol}_n K/\det\Lambda)^{1/n}\) and \(G_\Lambda(S)=|S\cap\Lambda|\). For every \(1\le j<n\) there exists a lattice subspace \(H\) of codimension \(j\) with
\[
 G_\Lambda(K)\le (C n v)^j G_\Lambda(K\cap H)
 \tag{1}
\]
for an absolute \(C\). No origin symmetry is assumed. The order \((cn)^j\) of the worst-case multiplier before \(v^j\) is necessary by the standard symmetric crosspolytope, already used by Alexander–Henk–Zvavitch and Freyer–Henk.

**Scope and credit.** Koldobsky's 2013 formulation is origin-symmetric. The symmetric all-codimension conclusion is already [Kiwi R193](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/discrete-geometry-and-tilings/r193-sharp-discrete-slicing/PROOF.md), which supplies the dual collision and large-width lattice skeleton used below; it is not claimed again. [Freyer–Henk, arXiv:2303.15976, Theorem 1.1 and §4](https://arxiv.org/pdf/2303.15976) study general centered bodies but obtain polynomial per-codimension constants in the count-normalized problem. [Regev's probabilistic symmetric hyperplane approach](https://arxiv.org/pdf/1608.04945) is another antecedent. The new assertion is the same sharp volume-normalized scale as R193 for general centered bodies: a symmetric core controls sparse fibers, while a single final Fradelizi comparison (not an iteration of centroid estimates) handles dense projections. No matching nonsymmetric theorem was located in a targeted search. Since the proof also gives \(\operatorname{vol}_n K/\det\Lambda\le4^nG_\Lambda(K)\), (1) implies \(G_\Lambda(K)^{(n-j)/n}\le(C'n)^jG_\Lambda(K\cap H)\) in the same full-span scope; no sharpness of the latter, different normalization is asserted.

## 1. Core, dual minima and coarse fibers

A linear change of coordinates reduces to \(\Lambda=\mathbb Z^n\), preserving \(v\), centering, and lattice subspaces. Put \(L=K-K\), \(K_0=K\cap(-K)\). The classical centroid asymmetry bound gives \(L\subset(n+1)K\); see [Freyer–Henk §4](https://arxiv.org/pdf/2303.15976#page=8), citing Schneider. By the Milman–Pajor intersection inequality for bodies of common centroid, \(\operatorname{vol}K_0\ge2^{-n}\operatorname{vol}K\) (apply it to \(K,-K\)). For this special case one can directly write \(f(x)=\operatorname{vol}(K\cap(x-K))\). Its support is \(2K\), it is log-concave, \(\int f=|K|^2\), and the probability of density \(f/|K|^2\) has mean zero, being a convolution. Jensen for \(\log f\) in this probability and then Jensen for \(t\log t\) over the uniform probability on \(2K\) give
\[
 \log f(0)\ge |K|^{-2}\int f\log f\ge
     \log\bigl(|K|^2/|2K|\bigr).
\]
All terms are integrable with \(0\log0=0\) and \(f>0\) on the interior. Also \(\operatorname{vol}L\le4^n\operatorname{vol}K\) by Rogers–Shephard.

Choose a maximal finite packing of translates of \(\tfrac12 K_0\), centered at points of \(K\), with pairwise disjoint interiors. By volume in \(K+\tfrac12 K_0\subset\tfrac32 K\), its size is at most \(6^n\). Maximality says the translates of \(K_0\) at these centers cover \(K\). In any affine rank-\(k\) lattice fiber parallel to \(H\), where the parallel lattice is \(\Gamma=H\cap\mathbb Z^n\), points within one covering translate of \(K_0\) and one class modulo \(2\Gamma\) inject to \(K_0\cap\Gamma\) by subtracting one of them and dividing by two. Thus every fiber contains at most \(6^n2^k\,G_{\mathbb Z^n}(K\cap H)\) points.

Let \(a_1\le\cdots\le a_n\) be the successive minima of \(L^\circ\) against \(\mathbb Z^n\). Every \(a_i\ge1\): a nonzero integer functional takes a nonzero value on some point of \(K\cap\mathbb Z^n\), and \(0\in K\). Choose \(T=C_0 n v\) with an absolute \(C_0\ge4\) large enough that Minkowski's second theorem, the reverse volume-product inequality, and Rogers–Shephard give
\[
 \prod_{i=1}^n a_i\le2^n/\operatorname{vol}(L^\circ)\le T^n.
 \tag{2}
\]
The second inequality is precisely the usual \(O(n)\) normalized lattice-width estimate, applied to \(L\) at the level of the polar volume. In particular \(T\ge1\). Write \(k=n-j,\ P=\prod_{i\le j}a_i\le T^j\). Independent integer normals attaining the first \(j\) minima have at most \(1+a_i\le2a_i\) integer levels on \(K\), since \(h_L(y)=h_K(y)+h_K(-y)\) is its total width along \(y\). The common kernel then gives
\[
 G_{\mathbb Z^n}(K)\le 12^n\,2^jP\,G_{\mathbb Z^n}(K\cap H).
 \tag{3}
\]
This suffices if \(j\ge n/2\) or \(P\le12^{-n}T^j\). Otherwise put \(B_r=\prod_{i\le r}(a_i/T)\). As in R193, the ordered tail means and (2) give \(12^{-n}<B_j\le B_r^{(n-j)/(n-r)}\) for \(r<j\). Hence for every \(0\le r\le j\),
\[
 \prod_{i\le r}a_i\ge144^{-n}T^r .
 \tag{4}
\]

## 2. Moderate volume: dual collisions without symmetry of the primal set

Fix \(A=16\cdot144\). Suppose \(T\le A^n\), and choose a constant \(D\) satisfying \(D\ge8(144A)^2\). Put \(R=DT\) and \(S=RL^\circ\cap\mathbb Z^n\). A translate of \((R/2)L^\circ\) contains at least its volume of lattice points by averaging over a unit cell; subtracting one of the lattice points embeds all of them in \(S\) by symmetry of \(L^\circ\). Thus \(|S|\ge D^n\) by (2).

For a lattice subspace \(W\) of rank \(r<j\),
\[
 |2RL^\circ\cap W\cap\mathbb Z^n|
 \le\prod_{i=1}^r\max(1,8R/a_i)
 \le144^n(8D)^r.
 \tag{5}
\]
For the first inequality refine residues modulo \(2^\ell\Gamma\), with \(\Gamma=W\cap\mathbb Z^n\), one binary scale at a time. In a current class, subtract one member and divide by \(2^\ell\). The differences lie in \((4R/2^\ell)L^\circ\cap\Gamma\), whose rank is at most \(\#\{i\le r:a_i\le4R/2^\ell\}\). Such a subgroup has at most \(2^{\mathrm{rank}}\) images modulo \(2\Gamma\), and each factor \(a_i\le4R\) contributes at most \(8R/a_i\) over all scales. The second inequality follows from (4) on the initial segment where factors exceed one.

Take two independent uniform points \(U,V'\) of \(S\). For each \(x\in K\cap\mathbb Z^n\), \(U\cdot x\) has at most \(2\lfloor R\rfloor+1\) values because \(x\in L\), so Cauchy–Schwarz gives
\[
 \Pr((U-V')\cdot x=0)\ge 1/(3R).
\]
For each fixed \(U\), (5) and \(r\le n/2-1\) give
\[
 \Pr(U-V'\in W\mid U)\le
 144^n(8D)^r/D^n
 \le (8D)^{-1}(144\sqrt8/\sqrt D)^n
 \le 1/(8R).
\]
The last inequality uses \(T\le A^n\). In particular the diagonal is included in the discarded event even at rank zero. Averaging over any surviving \(x\in K\cap W^\perp\cap\mathbb Z^n\) gives a dual difference outside \(W\) annihilating at least a \(1/(6R)\) fraction of them. Iterate \(j\) times from \(W=\{0\}\) to obtain (1). This argument needs symmetry only of the dual sampling body, not of the set of \(x\)'s.

## 3. Very large volume: one final centroid comparison

Now \(T>A^n\), so (4) yields \(a_1>16^n\). Use the successive restrictions of R193 on the **symmetric** body \(L\). Set \(E_0=\mathbb R^n,\ \Gamma_i=E_i\cap\mathbb Z^n,\ L_i=L\cap E_i\). For \(0\le i<j\), choose \(u_i\) minimizing \(h_{L_i}\) on \(\Gamma_i^*\setminus\{0\}\), set \(h_i=h_{L_i}(u_i)\), and take \(E_{i+1}=E_i\cap u_i^\perp\). Each \(u_i\) is primitive in the current dual. The minimum \(h_j\) is defined likewise in the final dimension \(k\). The dual-lift and integer-rounding argument of R193 gives \(h_{i+1}\ge h_i/2\): \(\Gamma_{i+1}^*\) is the orthogonal projection of \(\Gamma_i^*\), and a nonzero projected functional from \(z\in\Gamma_i^*\) has support \(\inf_{t\in\mathbb R}h_{L_i}(z+t u_i)\) by Hahn–Banach. Approximating \(t\) by the nearest integer increases support by at most \(h_i/2\), and the integer lift is nonzero. Also \(h_i\le a_{i+1}\), by restricting the first \(i+1\) original independent dual vectors, at least one of which is nonzero on \(E_i\).

For a symmetric body in dimension \(d\) with minimum dual support \(h\), the elementary covering-radius estimate \(\mu\le (2^d-1)/(2h)\) follows by induction: move the target to the closest integer level of a minimizing primitive dual vector at body-norm cost at most \(1/(2h)\), subtract a lattice point on that level, and apply the restricted estimate with minimum at least \(h/2\). There is a measurable lattice fundamental cell contained in \(\mu\) times the body, e.g. by closest-point assignment in its norm with translation-invariant tie breaking. Thus the cells for \((L_i,\Gamma_i)\) lie in \(\mu_iL_i\) with
\[
 \mu_i\le 2^{n-1}/a_1,\qquad (n+1)\mu_i\le1/(4n).
\]
These cells and their negatives lie in \(\beta(K\cap E_i)\) for \(\beta=1/(4n)\), by \(L\subset(n+1)K\). At the initial and final stages this yields the lattice count comparisons
\[
 G_{\mathbb Z^n}(K)\le (1+\beta)^n\operatorname{vol}_n K,\qquad
 G_{\mathbb Z^n}(K\cap E_j)\ge
  (1-\beta)^k\operatorname{vol}_k(K\cap E_j)/\det\Gamma_j .
 \tag{6}
\]
Indeed cells of points in \(K\cap E_i\) are contained in its \((1+\beta)\)-dilate and cover its \((1-\beta)\)-dilate, since differences with a cell representative belong to \(\beta(K\cap E_i)\). No centroid assertion about the restricted \(K\cap E_i\) is being made.

Let \(H=E_j,\ W=H^\perp\), and \(P_i=\pi_W(L_i)\), a symmetric body of dimension \(j-i\) in \(W\cap E_i\). Its central section perpendicular to \(u_i\) is exactly \(P_{i+1}\): any preimage of a point of \(P_i\cap u_i^\perp\) differs from that point by a vector in \(H\), which is perpendicular to \(u_i\). Its thickness in the \(u_i\) direction is \(2h_i/\|u_i\|\). The central volume slice is maximal by Brunn, so induction, with final zero-dimensional volume one, gives
\[
 \operatorname{vol}_j(\pi_W L)\le\prod_{i=0}^{j-1}\frac{2h_i}{\|u_i\|}.
 \tag{7}
\]
Since the \(u_i\) are primitive in the successive dual lattices, successive layer spacings give \(\det\Gamma_j=\prod_{i=0}^{j-1}\|u_i\|\) (the initial determinant is one). The **single** [Fradelizi centroid slice inequality](https://arxiv.org/pdf/2303.15976#page=7), (4.2) there, applied in the original centered \(K\) gives every parallel \(k\)-slice at most \(((n+1)/(k+1))^k\le e^j\) times the central \(k\)-volume. Fubini, \(K\subset L\), and (7) therefore show
\[
 \operatorname{vol}_n K
 \le e^j\frac{\operatorname{vol}_k(K\cap H)}{\det\Gamma_j}
              \prod_{i=0}^{j-1}2h_i .
\]
Combine with (6), using \((1+\beta)^n/(1-\beta)^k<2\) and \(\prod_{i<j}h_i\le P\le T^j\), to get (1). Finally the averaging-and-difference argument applied to \(\tfrac12 K_0\) gives \(G(K)\ge G(K_0)\ge 2^{-n}\operatorname{vol}K_0\ge4^{-n}\operatorname{vol}K\), as used in the stated count-normalized corollary.
