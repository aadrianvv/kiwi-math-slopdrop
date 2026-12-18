# Prescribed finite numbers of fixed points of Legendre–Fenchel type

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

[Iusem–Reem–Reich, J. Convex Anal. 26 (2019), 275–298, Remark 15.1](https://arxiv.org/pdf/1708.00464#page=21) expressly ask whether their fixed-point equation (1.1) can have a finite number of solutions greater than one. Yes: **every prescribed integer \(N\ge2\) occurs**, already with \(\tau=1\), \(c=w=0\) and \(\beta=0\). The entire solution set is explicit.

Take \(m=N-1\), let \(B=-2I+J_m\) on \(\mathbb R^m\) with \(J_m\) a single nilpotent Jordan block, and set
\[
 X=\mathbb R^m\oplus\mathbb R^m,\qquad E(x,y)=(y,Bx).
\]
The solutions to \(f(z)=f^*(Ez)\) on \(X\) are precisely
\[
 f=\iota_{U\oplus U^\perp},
 \qquad U\text{ a }B\text{-invariant subspace of }\mathbb R^m,
 \tag{1}
\]
where \(\iota_L\) is zero on \(L\) and \(+\infty\) elsewhere. A single Jordan block has exactly \(m+1\) invariant subspaces. In particular \(E(x,y)=(y,-2x)\) has exactly two fixed points, the two coordinate-axis indicators.

## 1. The cosquare orbit forces a linear-domain indicator

Every solution is proper lsc convex, as in the authors' Lemma 5.1. Write \(C=E^{-T}E=\operatorname{diag}(B,B^{-T})\). Conjugating the equation gives \(f^*(p)=f(E^{-T}p)\), hence \(f(Cz)=f(z)\) for all \(z\), the homogeneous specialization of their Lemma 5.2. Invertibility gives invariance for all integer iterates.

We claim that for every \(z\), the closed convex hull of \(\{C^j z:j\in\mathbb Z\}\) is its linear span \(L_z\). For a linear functional \(\ell\) nonzero on \(L_z\),
\[
 \ell(C^jz)=(-2)^j P(j)+(-1/2)^jQ(j) \quad(j\in\mathbb Z),
 \tag{2}
\]
where \(P,Q\) are real polynomials not both zero. Indeed \(B/(-2)\) and \(B^{-T}/(-1/2)\) are unipotent; raising either to integer powers uses the finite nilpotent binomial expansion, also for negative integers. If \(P\not\equiv0\), its term dominates as \(j\to+\infty\); along one parity it tends to \(+\infty\). If \(P\equiv0\), then \(Q\not\equiv0\), and the same holds along one parity as \(j\to-\infty\). A proper closed convex subset of \(L_z\) has a nonzero linear functional bounded above on it (separate a point of \(L_z\) outside the subset). This proves the claim, also trivially for \(L_z=\{0\}\).

If \(f(z)<\infty\), its entire orbit lies in the closed convex sublevel set at height \(f(z)\). Consequently \(f\) is finite and bounded above on \(L_z\). A convex function bounded above on a whole linear space is constant there, so \(f(z)=f(0)\) and the domain contains the entire cyclic span of every one of its points. The convex domain is therefore a linear subspace \(L\) (it is stable under all scalar multiples, then convexity gives addition), and \(C L=L\). Thus \(f=f(0)+\iota_L\), and conjugation yields
\[
 f^*(Ez)=-f(0)+\iota_{E^{-1}L^\perp}(z).
\]
Equality is equivalent to \(f(0)=0\) and \(E L=L^\perp\).

## 2. Exact number of subspaces and explicit two-point case

The two blocks of \(C\) have distinct eigenvalues \(-2\) and \(-1/2\), so their coordinate projections are polynomials in \(C\) by the Bézout identity for the two powers of the corresponding linear factors. Every invariant \(L\) is therefore \(U\oplus W\). The condition \(E L=L^\perp\) becomes
\(W=U^\perp,\ B U=W^\perp=U\). Conversely these two conditions give \(E L=L^\perp\), proving (1).

Choose the Jordan basis \(e_1,\ldots,e_m\) with \(J_m e_i=e_{i-1}\) and \(J_m e_1=0\). If \(U\ne0\) is invariant, let \(r\) be the largest index with nonzero coefficient in any vector of \(U\). The successive \(J_m\)-images of one such vector with nonzero \(e_r\) coefficient span \(\operatorname{span}(e_1,\dots,e_r)\) by triangularity. This is exactly \(U\); adjoining the zero space gives \(m+1\) choices.

For \(m=1\) there is also a direct diagnostic. If \((x,y)\) is in the domain, Fenchel's inequality and the invariant orbit give
\[
 2f(x,y)\ge\langle E(x,y),C^j(x,y)\rangle
      =xy\big((-2)^j-2(-1/2)^j\big).
\]
Its supremum over integer \(j\) is infinite unless \(xy=0\). Convexity puts the domain on one coordinate axis. If it contains a nonzero point, its full orbit is unbounded in both signed directions on that axis, forcing the constant indicator solution; a domain consisting only of the origin cannot equal the domain of its conjugate composed with \(E\).

The same argument with \(B\) diagonal and distinct eigenvalues \(-a_i<-1\) replaces (2) by a sum of negative exponential bases: using \(j\to+\infty\) on active expanding bases or \(j\to-\infty\) on active contracting bases gives exactly the same cyclic-space conclusion. There are then \(2^m\) coordinate choices for \(U\), so exactly \(2^m\) solutions in dimension \(2m\).

The authors' Examples 13.1–13.2 exhibit infinitely many fixed points for other operators (including an orthogonal rotation and \(-I\)); the exact finite-cardinality question is separately stated in their Remark 15.1, also in the [published HTML §15](https://journalofconvexanalysis.com/articles/jca26016/). Their squared identity is credited above. Targeted exact question/author/article, negative cosquare and two-axis literature searches and direct Cinna/Kiwi code searches for the authors, title keywords and arXiv number did not locate a prior answer. No claim of a classification for every nonsymmetric \(E\) is made.