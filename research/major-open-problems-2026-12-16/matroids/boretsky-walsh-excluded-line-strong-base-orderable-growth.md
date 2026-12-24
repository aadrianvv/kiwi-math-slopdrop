# A superlinear excluded-line lower bound for strongly base-orderable matroids

Proof draft, 18 December 2026.

[Boretsky–Walsh, “Excluding a line from positroids,” §7.2](https://arxiv.org/html/2512.14939v2#S7.SS2) ask for the maximum size of simple strongly base-orderable matroids with an excluded rank-two uniform minor, as a wider version of Problem 7.2. For gammoids and transversal matroids, the original Problem 7.2 was answered affirmatively by [Chen–Li, Theorem 1.1 and Corollary 1.2](https://arxiv.org/html/2609.21315v1#S1): the exact bound is \(\ell(r-1)+1\). The same scale is not even a constant-factor bound in the wider classes. The theorem below gives explicit witnesses; it does not determine their optimal growth exponent in \(\ell\).

**Theorem.** There is an absolute \(c>0\) such that for every sufficiently large integer \(\ell\) and every \(r\ge3\) there exists a simple connected strongly base-orderable rank-\(r\) matroid with no \(U_{2,\ell+2}\)-minor and at least \(c\ell^{4/3}(r-1)\) elements. In particular no uniform bound \(C\ell(r-1)\) holds for strongly base-orderable matroids, \(j\)-base-orderable matroids for any fixed \(j\), or the still larger class of \(M(K_4)\)-minor-free matroids.

## 1. Choosing many columns without a quadrilateral

Let \(q=5^m\), \(m\ge2\), take \(F=\mathbb F_{q^3}\) over \(K=\mathbb F_q\), and take an additive \(\mathbb F_5\)-hyperplane \(H\) of \(K\). Choose \(t\in F\setminus K\) whose monic minimal cubic over \(K\) has coefficient of \(T^2\) outside \(H\). This is possible: if \(t_0\notin K\), its degree is three, and replacing it by \(t_0+s\), \(s\in K\), subtracts \(3s\) from that coefficient. Define the set
\[
 X=\{ut+u^2 : u\in H\}\subset F.
\]
The map from \(H\) to \(X\) is injective, because for distinct \(u,v\) its value difference equals \((u-v)(t+u+v)\ne0\). In particular \(|X|=q/5\).

Consider the graphs of affine functions in \(F^2\), restricted to the abscissae in \(X\). No four such graphs have all six pairwise intersections at distinct points in \(X\times F\). To prove this, suppose otherwise and let their affine equations be \(y=s_i x+h_i\), \(i=1,2,3,4\). All slopes are distinct. Write \(x_{ij}\) for their six intersection abscissae; incident pairs of indices have different abscissae, as two intersections on the same graph with the same abscissa coincide. Subtract the first affine equation from all the others, making \(s_1=h_1=0\). Then \(h_j=-s_jx_{1j}\) and, for \(j,k>1\),
\[
 (x_{jk}-x_{1j})s_j=(x_{jk}-x_{1k})s_k.
\]
The ratios for the pairs \(23,34,24\) consequently give
\[
 (x_{23}-x_{12})(x_{34}-x_{13})(x_{24}-x_{14})
 =(x_{23}-x_{13})(x_{34}-x_{14})(x_{24}-x_{12}). \tag{1}
\]
All slope and difference cancellations here are nonzero.

Label the preimages \(u_{12},u_{13},u_{14},u_{23},u_{24},u_{34}\) in \(H\) by \(a,b,c,d,e,f\), respectively. Preimages on incident index pairs differ. On substituting \(x_{ij}=u_{ij}t+u_{ij}^2\), equation (1) says \(D(t)=0\), where
\[
\begin{split}
D(T)={}&(d-a)(f-b)(e-c)(T+d+a)(T+f+b)(T+e+c)\\
&-(d-b)(f-c)(e-a)(T+d+b)(T+f+c)(T+e+a).
\end{split}
\]
In the two monic products of three linear factors, the coefficient of \(T^2\) is the same sum \(a+b+c+d+e+f\in H\). Thus if \(D\ne0\) vanished at \(t\), it would be a scalar multiple of its minimal cubic, whose \(T^2\) to \(T^3\) coefficient ratio is outside \(H\), a contradiction.

It remains to rule out \(D=0\). All six prefactor differences are nonzero. Equality of leading coefficients then implies equality of the two monic products and hence of their multisets of sums. The sum \(d+a\) cannot equal \(d+b\) or \(e+a\), since \(a,b\) and \(d,e\) are incident label pairs; it must equal \(f+c\). In the same way \(f+b=e+a\), because \(f\ne d\) and \(b\ne c\); the remaining equality is \(e+c=d+b\). Set \(U=a-f,\ V=b-f,\ W=c-f\). Our sum identities give \(d=f+W-U\) and \(e=f+V-U\). The difference of the two prefactors simplifies to
\[
 -V(W-2U)(V-U-W)+W(W-U-V)(V-2U)
 =-2(V-W)(V-U)(W-U)\ne0,
\]
as \(a,b,c\) are pairwise distinct in odd characteristic. This contradicts equality of leading coefficients, completing the exclusion.

## 2. The rank-three matroid

Use the points \(X\times F\). Take all the restricted affine graphs as lines, together with each two-point subset lying within a single column as a separate line. Any two distinct points from different columns are on a unique graph, while same-column pairs are on exactly their own two-point line. Thus these lines, the empty set, singletons, and the whole ground set are the flats of a simple rank-three matroid \(N_q\): intersections of distinct lines have at most one point and, above a point, the lines through it partition all other points. The ground set is not itself a line. Equivalently its bases are the noncollinear triples.

A restriction isomorphic to \(M(K_4)\) would have four distinct three-point lines (the four triangular circuits), whose six pairwise intersections are distinct. The four ambient lines are distinct because each of those triples is an entire three-point line in the restriction, and they must be restricted affine graphs because they have at least three points. Section 1 excludes this. By the rank-three equivalence recalled by [Oxley (1987), Lemma 4.4, p. 238](https://www.math.lsu.edu/~oxley/o_87.pdf#page=27), crediting Ingleton and Davies, \(N_q\) is strongly base-orderable.

Each point lies on exactly \(|F|\) affine graphs, one for each slope, and on \(|F|-1\) same-column two-point lines. The nonloop parallel classes of a one-point contraction correspond exactly to these lines. Every rank-two restriction is contained in a line of \(N_q\), of size at most \(q/5\). A rank-two minor is obtained by either contracting no points of positive rank or contracting a single point and then deleting (additional contracted elements would be loops in that contraction). Thus \(N_q\) has no \(U_{2,2q^3}\)-minor. It has \(q^4/5\) elements. It is connected: a disconnected simple rank-three matroid has a singleton rank-one component, hence a coloop, whereas removing any point from \(N_q\) leaves too many points for a line.

## 3. Lifting to every rank

Parallel connection of two simple connected matroids \(M_1,M_2\) sharing one named point \(p\), retaining \(p\), has rank \(r(M_1)+r(M_2)-1\), size \(|M_1|+|M_2|-1\), and is simple and connected. For simplicity, each different-side pair of non-basepoint elements is independent by the rank formula below; for connectivity, the circuits within each factor survive and both factors contain \(p\). Strong base-orderability is preserved: [Bonin–Savitsky, §6 and Theorem 7.1](https://arxiv.org/pdf/1507.05521#page=19) give closure under parallel connections for all \(j\)-base-orderable classes, whence for their intersection, the strongly base-orderable class.

Here is the excluded-minor check, including what happens if the contracted set spans the common point. For a set \(A\) in the parallel connection \(P\), its rank is the sum of the ranks of \(A_i=A\cap E(M_i)\) in their factors, minus one exactly if \(p\) is spanned by \(A_i\) in both factors. Also \(P/p=(M_1/p)\oplus(M_2/p)\). Given a contracted set \(C\), if \(p\) is in its closure in \(P\), we may contract \(p\) too because it becomes a loop. A simple rank-two uniform restriction with at least four points of the remaining direct sum lies in one factor: otherwise each side contributes positive rank, both have rank one, and simplicity permits only one point on each side. If instead \(C\) does not span \(p\), the rank formula shows that \(P/C\) is the parallel connection of \(M_i/(C\cap E(M_i))\) on the still nonloop point \(p\). Suppose \(S\) is a simple rank-two uniform restriction of this connection, of size at least four. Both sides cannot have rank at least two on \(S\), by the same rank formula. If \(p\in S\), the side of rank at most one contributes only \(p\), and the restriction lies in the other side. If \(p\notin S\), the side of rank at most one contributes at most one element; if there is such an element \(x\), then the other side contributes at least three points and rank two. The rank correction must therefore apply, so \(x\) is parallel to \(p\) in its factor and in the connection. Replacing \(x\) by \(p\) gives the same uniform restriction in the other factor. This proves that any \(U_{2,s}\)-minor with \(s\ge4\) was already a minor of one factor.

Take the largest \(q=5^m\) with \(q^3\le(\ell+2)/2\), with \(\ell\) large enough that \(m\ge2\); then \(q^3>(\ell+2)/250\). Parallel connect \(a=\lfloor(r-1)/2\rfloor\) copies of \(N_q\) at a common point. When \(r\) is even, parallel connect one additional line \(U_{2,\ell+1}\), which is connected and strongly base-orderable (as is every uniform matroid). The resulting rank is exactly \(r\), and it avoids \(U_{2,\ell+2}\), since \(2q^3\le\ell+2\) and the extra line has only \(\ell+1\) points. Its cardinality is
\[
 1+\left\lfloor\frac{r-1}{2}\right\rfloor(q^4/5-1)+\mathbf1_{\{r\ \mathrm{even}\}}\ell.
\]
Because \(\lfloor(r-1)/2\rfloor\ge(r-1)/3\) for \(r\ge3\), this proves the theorem. The same witness belongs to every \(j\)-base-orderable class, while \(M(K_4)\) is not base-orderable and the latter class is minor-closed.

## 4. Relation to known constructions and scope

The linear-in-rank upper bound for the more general class with both minors excluded was already Kung's [1988 theorem](https://doi.org/10.1093/qmath/39.2.223), with a coefficient depending on \(\ell\); our bound is about the necessary growth of that coefficient, not a change in the rank exponent. The underlying affine graphs form the standard linear transversal design. The new constraint imposed on their column set is that four blocks cannot meet in all six distinct points, even across more than three groups. This is stronger than avoiding Pasch configurations in each restriction to three groups, as in [Chee et al. (2000), Lemma 8.18](https://doi.org/10.1016/S0166-218X(99)00228-0).

One other source of examples is the [Delcourt–Postle high-girth design theorem, Theorem 1.6](https://arxiv.org/pdf/2402.17856#page=2). For each fixed \(k\ge3\), use a girth-at-least-five \((v,k,2)\)-Steiner system at \(v=1+k(k-1)\lfloor(\ell+1)/k\rfloor\). Both design divisibilities hold, and four lines of an \(M(K_4)\) restriction would be four blocks spanning at most \(4k-6\) points, forbidden by the girth. Every point is on \((v-1)/(k-1)\le\ell+1\) lines. The preceding rank-three criterion and parallel connection similarly give arbitrarily large multiples of the gammoid scale if \(k\) is fixed first and \(\ell\) is sufficiently large depending on it. That route does not assert any growing-\(k\) design estimate. The explicit polynomial lower bound above is independent of it.
