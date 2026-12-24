# Four planar sections: a local embedding theorem and one exact example

**Status.** Independently checked within the project; not externally refereed. This answers the explicit four-shape example in [Álvarez Paiva, *An open problem in convex geometry*, MathOverflow (2014)](https://mathoverflow.net/questions/153824/an-open-problem-in-convex-geometry) and proves a local realization theorem for four arbitrary planar types. It does not settle the existence of four planar types admitting no common three-dimensional host.

## 1. A circle, square, regular hexagon and regular octagon coexist

Use Euclidean coordinates \((x,z)\in\mathbb R^2\times\mathbb R\). Let \(D\) be the horizontal unit disk at \(z=0\); in the three vertical planes with horizontal unit directions \(u_i\) at angles \(0,\pi/3,7\pi/12\), respectively, choose
\[
 C_i=\{(t u_i,z): |z|\le1,\ |t|\le b_i(|z|)\},\quad
 b_1(s)=1,\quad b_2(s)=1-s/2,\quad
 b_3(s)=\min(1,1+a-s),\quad a=\sqrt2-1.
\]
These are a square, a linear image of a regular hexagon, and a regular octagon (its vertices are \((\pm1,\pm a)\) and \((\pm a,\pm1)\) in its own coordinates). They are all centrally symmetric.

Each orthogonal projection of one specified section onto another section's plane lands within that section. The disk and the vertical planes have this property in both directions since all horizontal halfwidths at zero equal one and nowhere exceed one. Between vertical planes, the projection retains \(z\) and multiplies the horizontal coordinate by the cosine of their orientation difference. For planes 1 and 2, its absolute value is \(1/2\), and \(1/2\le b_2\le1\). For planes 1 and 3, the absolute cosine is \((\sqrt6-\sqrt2)/4<a\le b_3\le1\). For planes 2 and 3 it is \(1/\sqrt2\), and, by the two linear pieces of \(b_3\),
\[
 \min_{s\in[0,1]}\frac{b_3(s)}{b_2(s)}=2a,\qquad
 \min_{s\in[0,1]}\frac{b_2(s)}{b_3(s)}=1-a/2,
\]
both greater than \(1/\sqrt2\). For \(K=\operatorname{conv}(D\cup C_1\cup C_2\cup C_3)\), projection onto each given plane is therefore contained in its given section, and the reverse containment on that plane is immediate. The four sets are exactly the central sections of \(K\).

## 2. Local independent variation of four planar types

**Theorem.** Let \(B\) be the unit ball of a smooth strictly convex norm on \(\mathbb R^3\). Fix four distinct planes \(E_i\) through zero, no three of which contain a common line. Each of the four norm types of \(B\cap E_i\) can be perturbed independently in Banach–Mazur distance, and every sufficiently small quadruple of such perturbations is realized as the central section types of one centrally symmetric convex body, in the same four planes. Moreover, the host can be made arbitrarily close to \(B\) in Hausdorff distance as the four perturbations tend to zero. No smoothness or strict convexity is needed of the perturbed norms.

In particular, taking \(B\) Euclidean gives an open neighborhood of the Euclidean quadruple, in the space of all quadruples of planar norm types, containing no obstruction to joint isometric embedding.

We prove the two steps separately. Norm convergence below is uniform on compact subsets, equivalent to Hausdorff convergence of their unit balls to a fixed nondegenerate ball.

### Match intersection units by near-identity linear changes

For each \(i\), the three lines \(E_i\cap E_j\), \(j\ne i\), are distinct. Let \(x_1,x_2,x_3\) be their chosen unit vectors for the baseline norm \(g\) on \(E_i\), abbreviated in this paragraph. For a norm \(g'\) converging to \(g\), we can find an invertible linear map \(I+M\to I\) with
\[
 g'((I+M)x_j)=1,\qquad 1\le j\le3.
\tag{1}
\]
Indeed the derivative of the three equations at the baseline \(g',M=(g,0)\), in the linear-map variable, is \(M\mapsto (\ell_j(M x_j))_{j=1}^3\) with \(\ell_j=Dg(x_j)\). It has rank three. Write \(x_3=b_1x_1+b_2x_2\), with both \(b_i\ne0\). A linear dependence of the three rows, by freely specifying \(M x_1,M x_2\), would give \(c_i\ell_i+c_3 b_i\ell_3=0\) for \(i=1,2\). The \(\ell_j\) have norm one in the dual and are pairwise nonparallel: a common supporting functional would attain its maximum at two different unit points, contradicting strict convexity, and the negative-functional case follows by central symmetry. Thus the dependence is zero.

Choose a linear right inverse \(R:\mathbb R^3\to\operatorname{End}(E_i)\) of this derivative. The continuous map \(H_{g'}(z)=(g'((I+Rz)x_j)-1)_{j=1}^3\) has \(H_g(z)=z+o(|z|)\). On a sufficiently small fixed ball of radius \(r\), \(|H_g(z)-z|\le r/4\), and for \(g'\) sufficiently near \(g\), also \(\sup |H_{g'}(z)-H_g(z)|\le r/4\). Hence \(z\mapsto z-H_{g'}(z)\) maps this ball into itself; Brouwer gives a zero of \(H_{g'}\). The radius can be made as small as desired along a converging family, proving (1), with nonsmooth \(g'\) allowed. Pull back \(g'\) by \(I+M\) and make this change in each plane. The resulting balls \(C_i\) agree pairwise on their common lines, equal to the baseline intersection intervals there, and still converge to \(B\cap E_i\). Banach–Mazur closeness of norm types is enough because one can first choose representatives converging to the baseline by the definition of that distance.

### Extend supporting functionals simultaneously

For compatible \(C_i\) sufficiently close to the baseline, any normalized support functional \(\lambda\) of \(C_i\) extends to one \(L\) on \(\mathbb R^3\) with \(L\le1\) on every \(C_j\). We also have \(\sup_B L\le1+o(1)\) uniformly over these extensions chosen suitably as the perturbations vanish.

To prove both assertions, suppose along a sequence of perturbations there is a selected normalized support functional \(\lambda_m\) in a fixed \(E_i\) with no such extension, or no extension with \(\sup_B L\le1+\epsilon\) for some fixed \(\epsilon>0\). Pass to a subsequence on which \(\lambda_m\to\lambda_0\) and supporting points \(x_m\to x_0\in B\cap E_i\). Norm convergence ensures \(\sup_{B\cap E_i}\lambda_0=\lambda_0(x_0)=1\). The unique support functional \(L_0\) of \(B\) normalized at \(x_0\) restricts to \(\lambda_0\) because any support on the section extends to \(B\) by Hahn–Banach and \(B\) is smooth. By strict convexity it is strictly below one on every baseline section not containing \(x_0\).

If \(x_0\) lies in no other plane, any extensions of \(\lambda_m\) tending to \(L_0\) eventually respect all those strict gaps. If \(x_0\in E_j\) as well, there is only one such \(j\), since \(x_0\ne0\) and no triple has a common line. The restriction of \(\lambda_m\) to \(E_i\cap E_j\) has dual norm at most one for \(C_j\), as the two norms agree on that line. Extend it to a functional \(\nu_m\) of norm at most one on \(E_j\) by Hahn–Banach. Any subsequential limit attains one at \(x_0\) and is a normalized support of \(B\cap E_j\). Smoothness gives the unique limit \(L_0|_{E_j}\). Combining \(\lambda_m,\nu_m\), which agree on the crossing line, gives a unique ambient linear form tending to \(L_0\). It eventually respects the strict gaps on the other two sections. In both cases the ambient dual norm tends to one, proving the assertions.

Let \(\epsilon\downarrow0\) be an upper bound on the excess \(\sup_B L-1\) for the chosen extensions; it tends to zero with the perturbations. Take the convex hull of the \(C_i\) together with \((1+\epsilon)^{-1}B\). Every supporting inequality of each \(C_i\) holds on this hull by the corresponding extension, so the sections in the four planes are precisely the \(C_i\). The hull is centrally symmetric and converges to \(B\): it contains the indicated smaller copy of \(B\), and every \(C_i\) converges to a subset of \(B\). This proves the theorem.

## Source and scope

- The specific circle/square/hexagon/octagon question appears in the January 8, 2014 addition to the [MathOverflow original](https://mathoverflow.net/questions/153824/an-open-problem-in-convex-geometry). The main question there is whether some four norms cannot have a common host, not whether the displayed example works.
- [Rolewicz, *Plane sections of centrally symmetric convex bodies*, Israel J. Math. 4 (1966), 135–138](https://link.springer.com/article/10.1007/BF02937458) already shows a nonuniversality example with **three coaxial** sections. The local theorem deliberately uses a different arrangement, with no triple common line.
- The results do not contradict nonexistence of a universally isometric finite-dimensional space (Bessaga, 1958); the host here may depend on the tuple. Searches of the original source and of local simultaneous norm-extension work did not locate the theorem above or the explicit four-shape construction, but priority is provisional.
