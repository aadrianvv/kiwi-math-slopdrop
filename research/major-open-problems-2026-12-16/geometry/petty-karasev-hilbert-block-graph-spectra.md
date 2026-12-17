# A two-distance graph construction for the Karasev–Petty question

17 December 2026. Research note. This gives exact infinite dimension families, not all pairs. Write \(E^a\oplus_p E^b\) for the norm \((\|x\|_2^p+\|y\|_2^p)^{1/p}\), with \(p=\infty\) interpreted as the maximum. An equilateral set has all distances between distinct points equal.

**Theorem.** Let \(q\ge3\) be any prime power and \(2\le t\le q-1\). Put
\[
a=(q-1)(q+1-t),\qquad b=t(q-1).
\]
For every \(1\le p\le\infty\), \(E^a\oplus_p E^b\) contains an equilateral set of \(q^2=a+b+1\) points. The two component sets have exact affine dimensions \(a,b\), and each has two distinct positive distances. For every fixed noninteger aspect ratio \(R>1\), there is a sequence of these pairs tending to infinity with \(\max(a,b)/\min(a,b)\to R\) for which Lin's 2019/2020 orthogonal-simplex criterion fails.

## 1. Complementary distance ranks

Let \(G\) have \(N\) vertices, adjacency matrix \(A\), and let \(P=I-\boldsymbol1\boldsymbol1^{\mathsf T}/N\) be the orthogonal projection onto the mean-zero space. Suppose \(PAP\) restricted to that space has exactly two eigenvalues \(r>0\) and \(s<-1\) with multiplicities \(b\) and \(a\), respectively. In particular \(a+b=N-1\). For nonedges and edges, respectively, give tentative \(X\) distances \(x,Ux\) with \(U=\sqrt{1+1/r}>1\), and tentative \(Y\) distances \(y,Vy\) with \(V=\sqrt{1+1/s}\in(0,1)\). For \(1\le p<\infty\) put
\[
x^p=\frac{1-V^p}{U^p-V^p},\qquad
y^p=\frac{U^p-1}{U^p-V^p}.
\tag{1}
\]
These are strictly between zero and one; they give both \(x^p+y^p=1\) and \((Ux)^p+(Vy)^p=1\), so the edge distances \(Ux,Vy\) also lie strictly between zero and one. For \(p=\infty\) take \(x=1/U,\ y=1\), so the maximum is one in both cases.

A hollow symmetric proposed squared distance matrix \(D\) is Euclidean exactly when \(-PDP/2\) is positive semidefinite, and its rank then equals the affine dimension. Indeed this is the Gram matrix of a centered realization in the Euclidean case, and conversely any factorization as a Gram matrix gives distances \(G_{ii}+G_{jj}-2G_{ij}=D_{ij}\), using the zero diagonal of \(D\). In this instance the two centered Gram matrices restricted to \(\boldsymbol1^\perp\) are
\[
B_X=\tfrac{x^2}{2}(I-r^{-1}PAP),\qquad
B_Y=\tfrac{y^2}{2}(I-s^{-1}PAP).
\tag{2}
\]
Both vanish on constants. The first has exactly the \(r\)-eigenspace as its centered kernel and is strictly positive on the \(s\)-eigenspace; the second has the opposite behavior. They give centered Euclidean realizations \(X_i\in E^a,Y_i\in E^b\) of the proposed distances. The paired points \((X_i,Y_i)\) are the desired equilateral set. Moreover they are affinely independent, since the Gram matrix \(B_X+B_Y\) is positive definite on \(\boldsymbol1^\perp\).

This characterizes the **two-distinct-positive-component-distance realization** in complementary total dimension for \(1\le p<\infty\). Indeed in any such realization call the larger \(X\) distance the edge distance. Unit equilateral distance makes the \(Y\) edge distance strictly smaller than the nonedge distance. As both component distances are positive, the ratio \(U\) of the \(X\) edge to nonedge distance exceeds one, and the corresponding ratio \(V\) for \(Y\) is in \((0,1)\). Formula (2) therefore applies with \(r=1/(U^2-1)>0,\ s=1/(V^2-1)<-1\). The kernel multiplicities have to be \(b,a\), hence they exhaust the mean-zero spectrum. It is not a characterization of all equilateral configurations in these norms, and does not require \(G\) regular. For regular graphs the two embeddings are spherical: on either component the row sums of its squared distance matrix are constant, which is equivalent to equal squared radii after centering.

## 2. Prime-power construction and scope beyond Lin

Use the \(q^2\) points of the affine plane over \(\mathbb F_q\). Choose any \(t\) of the \(q+1\) directions and join distinct points if their joining line has one of the chosen directions. For each direction let \(M_i\) be the matrix of being on the same parallel-class line, including the diagonal. Every off-diagonal pair shares at most one of these relations, so \(A=\sum_i(M_i-I)\). On \(\boldsymbol1^\perp\), \(M_i\) is \(q\) times the orthogonal projection onto the \((q-1)\)-dimensional mean-zero subspace of functions constant on its parallel-class lines. These subspaces for distinct directions are orthogonal: the sums of their respective line-values are zero and any two lines in distinct directions meet at a single point. Thus \(PAP\) has eigenvalues \(q-t\) and \(-t\), of multiplicities \(t(q-1)\) and \((q+1-t)(q-1)\) respectively. Our range of \(t\) makes \(q-t>0\) and \(-t<-1\), and applying Section 1 proves the theorem.

For the stated distinction from Lin, set \(m=\min(a,b)\), \(n=\max(a,b)\). Any prescribed limit \(n/m\to R>1\) is obtained by choosing \(t/(q+1)\) tending to \(1/(R+1)\) and letting \(q\) increase through prime powers. If \(R\) is not an integer, then in Lin's Theorem 4 notation \(c=1+\lfloor n/(m+1)\rfloor\) is eventually constant, while both \(\alpha=m+1-\beta\) and \(\beta=n-(c-1)(m+1)\) tend to infinity. Put \(h=\sqrt{(c-1)/c}\) and \(j=\sqrt{c/(c+1)}\). The limiting left minus right in Lin's criterion is
\[
\frac{(1-h)^2+(1-j)^2}{2}-\left(1-\sqrt{\frac{h^2+j^2}{2}}\right)^2
=2\left(\sqrt{\frac{h^2+j^2}{2}}-\frac{h+j}{2}\right)>0
\]
because \(0<h<j\). So its regular-simplex-group construction does not verify these pairs. This is a comparison to a sufficient prior condition, not a claim that Lin ruled out their equilateral sets.

## 3. Primary comparisons

The graph embedding in isolation is classical: see [Roy, *Minimal Euclidean representations of graphs*](https://arxiv.org/abs/0812.3707), [Alfakih, *On representations of graphs as two-distance sets*](https://arxiv.org/abs/1808.05915), and [Nozaki–Shinohara, *A geometrical characterization of strongly regular graphs*, Theorem 4.5](https://doi.org/10.1016/j.laa.2012.05.040) (see also [Musin, Remark 3.1](https://arxiv.org/html/1608.03392v4)) for eigenspace descriptions and, in the spherical case, complementary graph dimensions. The affine-plane graph and its projectors are also standard Latin-square-type graph constructions; the proof above does not require any new spectral result about them. The application is the simultaneous normalization of the two complementary-distance representations so their paired points are equilateral in **one norm**, and its use on the Karasev subproblem of Petty's conjecture in exact dimension families beyond the known cluster criterion.

[Lin, *Equilateral sets in the \(\ell_1\) sum of Euclidean spaces*, 2019/2020](https://doi.org/10.1007/s13366-019-00455-w) treats the Karasev question, including all \(\min(a,b)\le27\), equal dimensions, and a criterion for other dimensions. [Chen–Gui–Tang–Xiong, *Few distance sets in \(\ell_p\) spaces and \(\ell_p\) product spaces*](https://arxiv.org/html/2009.12512v2) study **upper** bounds in this norm. Focused searches did not locate the explicit prime-power equilateral families or this application of the complementary spectral embedding. Given the familiar embeddings, treat the result as a verified partial family with conservative novelty and relevance, not a new embedding method or a full result on the two-block question.