# Distinct planar convex bodies with the same floating bodies at all depths above a cutoff

Research draft, December 18, 2026.

**Theorem.** For every chosen \(0<\alpha_*<4/9\), there exist noncongruent planar convex quadrilaterals of equal area whose convex floating bodies agree at every relative cap level \(\alpha\geq\alpha_*\). Their common floating body at \(\alpha_*\) has nonempty interior. Thus even the whole family of nonvanishing upper depth levels need not determine the convex body if the measurements stop at any prescribed positive cutoff. The bodies can be chosen as arbitrarily close equal-area truncations of the same triangle.

**Exact question and literature.** [Victor Glasgo's 2020 dissertation, abstract p. viii and §1.3.2](https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=case1586291378035804&disposition=inline#page=9) asks whether one convex body can be the floating body of two different bodies, in the intersection-of-halfspaces sense of Schütt–Werner (1990) and Bárány–Larman (1988). Glasgo gives stability estimates but does not claim injectivity or assume smooth/strictly convex input in this question. Here the ambiguity holds at the same positive absolute cap area as well as relative level, with nonempty interior and noncongruent originals. It does not concern Dupin's boundary of section centroids, the metronoid/Ulam floating body, or directional cut offsets in every direction: an inactive supporting cut is exactly where these data differ. The triangular depth formula below is classical, e.g. [Rousseeuw–Ruts, *Metrika* 49 (1999), §5.3](https://doi.org/10.1007/PL00020903) and [Gupta, arXiv:1604.02635, p. 11](https://arxiv.org/pdf/1604.02635#page=11); we include a direct proof. [Nagy, arXiv:1810.09207](https://arxiv.org/abs/1810.09207) exhibits distinct general probability distributions with identical halfspace depth everywhere. That does not give two uniform measures on distinct convex bodies, for which the **full** function recovers their support. Our result concerns truncated depth data for a uniform convex body, not the characterization of a known triangle's full depth among all measures.

## 1. The triangle depth and its two tangent cuts from a vertex

For a convex body \(K\) and \(p\in\mathbb R^2\), write
\[
G_K(u,p)=\operatorname{area}(K\cap\{z:\langle z-p,u\rangle\ge0\}),\qquad
D_K(p)=\min_{u\in S^1}G_K(u,p).
\]
The function \(G_K\) is jointly continuous by dominated convergence, since every line has area zero. Its minimum is attained on the compact circle, and \(D_K\) is continuous. The absolute-\(\delta\) convex floating body is \(\{p:D_K(p)\ge\delta\}\). Indeed for each direction the tail area decreases continuously and strictly between the extreme supporting offsets, and the cap constraint means that the halfplane boundary through \(p\) is no farther out than the unique cut of area \(\delta\). A relative level \(\alpha\) is the absolute level \(\alpha\,\operatorname{area}K\). Outside \(K\) the depth is zero by separation.

Let \(K\) be an equilateral triangle of area \(1\) with barycentric coordinates \(x,y,z\). For \(0<\delta<4/9\) its floating body is
\[
M_\delta=\{(x,y,z)\in K:xy,xz,yz\ge\delta/4\}.
\tag{1}
\]
To verify this, a cap of area \(\delta\) isolating the \(x\)-vertex meets its two edges at fractions \(s,t\in(0,1]\) measured from that vertex, with \(st=\delta\). Its retained inequality is \(y/s+z/t\ge1\), which follows from \(yz\ge\delta/4\) by arithmetic–geometric mean. Conversely sort the barycentric coordinates \(x\le y\le z\); it suffices to force \(xy\ge\delta/4\). For caps isolating the \(z\)-vertex the retained inequalities include \(x/\delta+y\ge1\). Hence \(x/y\ge\delta\), since otherwise \(y>1/2\) contrary to \(x\le y\le z\) (and \(y=0\) is already impossible). The minimum of \(x/s+ys/\delta\) over \(s\in[\delta,1]\) is now attained at \(s=\sqrt{\delta x/y}\), so the inequalities imply \(2\sqrt{xy/\delta}\ge1\). Finally a two-vertex cap has retained triangle at the other vertex, with \(st=1-\delta\) and retained inequality, after permuting coordinates, \(y/s+zs/(1-\delta)\le1\), \(s\in[1-\delta,1]\). This is convex as a function of \(s\), so it follows from the two endpoint inequalities. Each endpoint corresponds to a cut through a vertex, already among the one-vertex cap constraints by including \(s=1\) or \(t=1\). This establishes (1) for all allowed cuts.

In particular \(D_K=4\min(xy,xz,yz)\) on \(K\), its maximum is \(4/9\) at the centroid \(o\) alone, and \(M_\delta\) has interior for \(\delta<4/9\). To check the endpoint, if \(x\le y\le z\) then \(xy\le x(1-x)/2\le1/9\), with equality only when all equal; at the centroid a line parallel to an opposite side cuts off the area \(4/9\).

Denote the \(x\)-vertex by \(a_0=(1,0,0)\). For every \(0<\delta<4/9\) the only two supporting lines to \(M_\delta\) through \(a_0\) have exterior cap area **strictly greater** than \(\delta\). Let \(b\in(0,1/3)\), \(a=(1-b)/2\) solve \(ab=\delta/4\) (the smaller root of \(b(1-b)=\delta/2\)). The two points \((a,b,a)\) and \((a,a,b)\) belong to \(M_\delta\). At \((a,b,a)\), the tangent inequalities from \(xy\ge ab\) and \(yz\ge ab\) are
\[
a y+b x-2ab\ge0,\qquad a y+b z-2ab\ge0 .
\]
They are valid by arithmetic–geometric mean. At \(a_0\) their respective left sides are \(b^2>0\) and \(-2ab<0\). A positive linear combination therefore supports \(M_\delta\) at \((a,b,a)\) and passes through \(a_0\); explicitly it is \(a y-b z=0\), with \(a y-b z\ge0\) on \(M_\delta\). Symmetry gives \(a z-b y=0\) at the other point. The two lines are distinct as \(a>b\), and are all the supporting lines through \(a_0\) because \(a_0\) is exterior to a compact planar convex body with interior (the two lines are the boundary rays of its visibility cone). Each line cuts off the exterior triangle of area
\[
\frac{b}{a+b}>\delta=4ab.
\tag{2}
\]
For example \(a y=b z\) meets the side \(x=0\) at \(y=b/(a+b)\), and the exterior triangle adjoins the \(z\)-vertex. The strict inequality follows from \(4a(a+b)=4a(1-a)<1\). At \(\delta=4/9\), the only line through \(a_0\) and the centroid is the median line and each side has area \(1/2>4/9\).

## 2. A tip that none of the relevant depth minimizers uses

Fix \(\tau\in(0,4/9)\) and take \(C=M_\tau\). For every \(p\in C\), no halfplane minimizing \(D_K(p)\) can have a boundary passing through \(a_0\). Indeed if \(G_K(u,p)=D_K(p)=\delta\), then the halfspace \(\{\langle z,u\rangle\le\langle p,u\rangle\}\) is one of the retained constraints defining \(M_\delta\), and since \(p\in M_\delta\) its boundary supports \(M_\delta\) there. Equation (2) rules out its passing through \(a_0\) if \(\delta<4/9\); the centroid computation rules it out at the endpoint.

Compactness makes this strictness uniform. On the compact set of \((p,u)\in C\times S^1\) satisfying \(\langle p-a_0,u\rangle=0\), the continuous excess \(G_K(u,p)-D_K(p)\) has a positive minimum. Therefore there is a closed ball \(U\) of positive radius about \(a_0\) and a number \(\eta>0\) such that
\[
G_K(u,p)\ \ge\ D_K(p)+\eta
\quad\text{whenever }p\in C\text{ and the line through }p\text{ perpendicular to }u\text{ meets }U .
\tag{3}
\]
Indeed the latter condition bounds \(|\langle p-a_0,u\rangle|\) by the radius, and any sequence of failures as radii shrink would limit to the compact set above.

Now remove from the tip \(a_0\) two different small triangles, each of area \(\epsilon>0\) and both contained in \(U\), making retained quadrilaterals \(K_1,K_2\). Choose \(\epsilon<\eta\). For each \(p\in C\), a cut through \(p\) that meets \(U\) has \(K_i\)-cap area \(\ge D_K(p)+\eta-\epsilon>D_K(p)\), and cannot minimize \(D_{K_i}(p)\), since \(K_i\subset K\) gives \(D_{K_i}(p)\le D_K(p)\). A line missing \(U\) sees either both equal removed masses on its outer side or neither, since \(U\) is connected. Such a cut has the same cap area for \(K_1\) and \(K_2\). Consequently \(D_{K_1}=D_{K_2}\) throughout \(C\). Outside \(C\), both are bounded above by \(D_K<\tau\). Therefore
\[
(K_1)_\delta=(K_2)_\delta\qquad\text{for every absolute }\delta\ge\tau
\tag{4}
\]
(where levels beyond the maximal depth are empty). This gives equality of the whole intersection of halfspaces, not merely equality of a subset of cap planes.

Concretely cut at fractions \((h,h)\) of the two sides from \(a_0\) for \(K_1\), and at \((2h,h/2)\) for \(K_2\). Each removes area \(h^2\) and for small \(h>0\) fits in \(U\). These are noncongruent: \(K_1\) has two side lengths \(1-h\) relative to the old side length \(1\), while the four relative lengths of \(K_2\) are \(1,1-2h,1-h/2,h\sqrt{13}/2\), all distinct for small \(h\). For the stated relative level take \(\tau=\alpha_*/2\) and \(h\) so small that \(1-h^2>1/2\); then \(\alpha(1-h^2)>\tau\) for all \(\alpha\ge\alpha_*\), so (4) applies. Finally \(D_{K_i}(o)\ge4/9-h^2\), which is strictly above \(\alpha_*(1-h^2)\) for small \(h\). Continuity gives nonempty interior at the prescribed cutoff. No two fixed distinct uniform convex bodies can agree at every positive level down to zero, since the union of the positive-depth regions has closure equal to the body.
