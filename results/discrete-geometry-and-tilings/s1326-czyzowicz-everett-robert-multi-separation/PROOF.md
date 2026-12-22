# Square-root-loss planar separation with several members on the small side

17 December 2026. For a compact planar convex body \(K\) with interior, let \(f_K(j,k)\) be the least \(n\) such that every family of \(n\) pairwise disjoint translates of \(K\) has \(j\) whole members on one side of a line and \(k\) whole members on the other. Other members may be cut. The old \(j=1\) square-root order is due to Czyzowicz–Everett–Robert; this note concerns the several-member extension and angular quantiles.

**Theorem.** There is an absolute constant \(C\) such that for every \(1\le j\le n\), any \(n\) pairwise interior-disjoint translates of any one planar convex body \(K\) admit a line with at least \(j\) whole members strictly on one side and at least \(n-C\sqrt{nj}\) whole members strictly on the other. The same is true with \(C=C(R)\) for different planar bodies \(p_i+K_i\) if \(\mathbb B^2\subset K_i\subset R\mathbb B^2\) for all \(i\). The bound is understood as vacuous on the second side when \(n-C\sqrt{nj}<0\).

For each fixed \(j\ge1\), uniformly in \(K\),
\[
f_K(j,k)=k+\Theta_j(\sqrt{k})\qquad(k\to\infty).
\]
The lower bound already holds with disjoint boundaries and absolute positive leading constant. No matching dependence on growing \(j\) is claimed.

## 1. Angular quantile-strip estimate

Let \(P\subset\mathbb R^2\) have \(n\) points separated by distances at least \(2\). For \(u\in S^1\) let \(h_j(u)\) be the \(j\)th largest of the \(n\) projections \(p\cdot u\), counted with multiplicity. For fixed \(w>0\), define \(U_p=\{u:p\cdot u\ge h_j(u)-w\}\). Then for arc length \(|\cdot|\) and \(0<\alpha\le2\pi\),
\[
|\{p:|U_p|\ge\alpha\}|\le \min\{n,C_w j/\alpha^2\},\qquad
\int_{S^1}|\{p:u\in U_p\}|\,du\le C'_w\sqrt{nj}. \tag{1}
\]

For the first assertion, fix \(p\). A direction \(u\) belongs to \(U_p\) exactly when at most \(j-1\) of the open arcs \(E_q=\{u:(q-p)\cdot u>w\}\), \(q\ne p\), contain \(u\). This also covers projection ties, because the excluded comparison is strict. The set \(U_p\) is closed. Call \(q\) near when \(|q-p|<2w\); there are at most \((2w+1)^2\) near points by disjoint open unit disks. Each far arc \(E_q\) has length between \(2\pi/3\) and \(\pi\), and its complement length is at least \(\pi\).

Subdivide the circle into eight fixed closed arcs \(I\) of length \(\pi/4\) with disjoint interiors. On each, a far arc is empty, whole, a prefix or a suffix, with matters of endpoint membership decided by the strict inequality. If \(U_p\cap I\) is nonempty, denote its first and last points by \(a,b\) in the arc coordinate. Every far prefix endpoint strictly between \(a,b\) comes from an exclusion active at \(a\), so there are at most \(j-1\) such endpoints. Every far suffix endpoint strictly between \(a,b\) comes from an exclusion active at \(b\), so again there are at most \(j-1\). Add the at most \(2(2w+1)^2\) endpoints of near arcs. Between these endpoints the allowed status is constant: counting the endpoints as potential isolated components proves \(U_p\cap I\) has \(O_w(j)\) components. Empty and singleton cases require no estimate. Thus \(U_p\) is a union of at most \(M_w j\) closed arcs, including singleton components (and allowing the entire circle).

Set \(\delta=\alpha/(8M_wj)\) and write \(r_\delta u\) for rotation of \(u\) through \(\delta\). For \(|U_p|\ge\alpha\), removing the arcs' portions that can leave \(U_p\) under this rotation removes at most \(M_wj\delta\) in length, as each component loses at most one terminal interval of length \(\delta\). In particular
\[
|\{u:u,r_\delta u\in U_p\}|\ge \alpha/2. \tag{2}
\]
Now fix \(u\), write \(v=r_\delta u\), and consider all points eligible in both directions. At most \(2(j-1)\) of them can lie strictly above \(h_j(u)\) or \(h_j(v)\); all the rest lie in the intersection of the two strips \([h_j(u)-w,h_j(u)]\), \([h_j(v)-w,h_j(v)]\) in the respective projected coordinates. Their disjoint open unit disks lie in the parallelogram given by widening each strip by \(1\) on each side; its area is \((w+2)^2/\sin\delta\), since the projection-coordinate Jacobian is \(\sin\delta\). Thus for every \(u\), the number of doubly eligible points is at most \(2(j-1)+C_w/\delta\). Integrating in \(u\) and using (2) gives \(O_w(j/\alpha+j/\alpha^2)=O_w(j/\alpha^2)\) points with \(|U_p|\ge\alpha\). Integrating the tail bound over \((0,2\pi)\), with the split at \(\sqrt{C_wj/n}\) when this lies in the interval, gives \(\sum_p|U_p|=O_w(\sqrt{nj})\). This is the second assertion by Fubini.

## 2. Separation and matching fixed-\(j\) lower bound

After affine John normalization, translates of the same \(K\) satisfy \(\mathbb B^2\subset K\subset2\mathbb B^2\). Translation preserves the family under the affine map, and this normalization and the condition on differing \(K_i\) both imply 2-separated centers because the inscribed open unit disks are disjoint. Use (1) with \(w=2R+1\) and choose a direction \(u\) at which at most \(C(R)\sqrt{nj}\) centers belong to the tested upper quantile band \(\{p:p\cdot u\ge h_j(u)-w\}\) (which also contains the highest \(j\) centers). The line \(x\cdot u=h_j(u)-R-1/2\) lies strictly below every point of at least \(j\) bodies with center projection at least \(h_j(u)\). Every center outside the band satisfies \(\sup_{x\in p_i+K_i}x\cdot u<h_j(u)-R-1\), so all those bodies lie strictly below the line. Taking \(n=\lceil(\sqrt k+C\sqrt j)^2\rceil\), with \(C\ge1\) large enough, gives \(n\ge j\) and \(n-C_{\mathrm{thm}}\sqrt{nj}\ge k\). This gives \(f_K(j,k)\le k+O(\sqrt{kj}+j)\) uniformly in both indices, with \(O\) absolute.

For the lower bound normalize the common \(K\) as above and use the vertices of a regular \(n\)-gon on the circle of radius \(n\) as centers. Their minimum distance is \(2n\sin(\pi/n)>4\) for \(n\ge3\). For each direction \(u\), at least \(\sqrt n/\pi-1\) centers have angular distance at most \(n^{-1/2}\) from \(u\), so project at least \(n-1/2\). Their projections are at least \(h_1(u)-1/2\). If a line has even one whole member \(p+K\) on its positive side, every whole member \(q+K\) on the other side must satisfy
\[
q\cdot u\le p\cdot u-h_K(u)-h_K(-u)\le h_1(u)-2,
\]
where \(h_K\) is the support function of \(K\). Thus at least \(c\sqrt n\) centers are inaccessible on the large side uniformly in \(u\) and \(j\ge1\). Taking \(n=k+\lfloor(c/2)\sqrt k\rfloor\) fails to have \((j,k)\)-separation for all large \(k\), proving the claimed lower bound by monotonicity. For \(j\) fixed the upper and lower bounds match in order.

## 3. Prior and scope

[Tverberg 1979](https://doi.org/10.7146/math.scand.a-11840) asks the one-side selection question for general disjoint planar convex sets, including degenerate ones. [Czyzowicz–Everett–Robert, SWAT 1994](https://doi.org/10.1007/3-540-58218-5_10) and [journal version, 1997](https://doi.org/10.1142/S021819599700034X) already obtain one translate versus \(n-c_K\sqrt n\), exactly the square-root order on the \(j=1\) side ([author-institution abstract](https://pure.etsmtl.ca/en/publications/separating-translates-in-the-plane-combinatorial-bounds-and-an-al-2/)). We do not claim either that order or the first use of a shape-normalized argument. The full 1997 text was not accessible in the initial check; its exact statement beyond those advertised in the abstract is a remaining priority check.

[Alon–Katchalski–Pulleyblank 1989, Theorems 1.1–1.2 and 4.1](https://link.springer.com/content/pdf/10.1007/BF02187724.pdf) give the larger \(O(\sqrt{n\log n})\) occupancy bound uniformly over *all* parallel strips of fixed width in a good direction (after splitting wide strips into width-two strips). In particular choosing the \(j\)th-level anchoring line in that direction gives the same \((j,n-O(\sqrt{n\log n}))\) type of separation, independently of \(j\). Our loss is smaller when \(j=o(\log n)\), including all fixed \(j\); their bound should be preferred for large \(j\). Their lower bound on worst occupancy over all parallel lines does not apply to the order-statistic anchored angle average (1). [Pach–Tardos](https://cims.nyu.edu/~pach/publications/tverberg.pdf) study distinct two-versus-two and much more general arbitrary-family questions. Focused searches did not recover the several-member square-root guarantee or the angular quantile bound. No result for arbitrary or degenerate noncomparable convex sets or a new balanced threshold is claimed.


**Earlier one-translate bound.** The [1994 preliminary theorem, pp. 107–108](https://page-one.springer.com/pdf/preview/10.1007/3-540-58218-5_10) already proves the one-translate square-root-loss bound in an arbitrary fixed orientation interval. No novelty is claimed for that order at j=1. The several-translates result and angular estimate above are the scope under priority review; the full 1997 text was not available during the prior-art check.
