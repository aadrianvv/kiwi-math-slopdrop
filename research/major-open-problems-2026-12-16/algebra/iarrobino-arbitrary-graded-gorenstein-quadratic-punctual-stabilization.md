# Quadratic stabilization without a compressed Hilbert function

Research manuscript, 19 December 2026. Companion extending [the compressed-top punctual stabilization theorem](iarrobino-compressed-gorenstein-quadratic-punctual-stabilization.md). Let \(F=F_d+\cdots+F_0\in\mathbb C[Y_1,\ldots,Y_s]\), \(d\ge3\), with \(F_d\) concise. Suppose \(\dim\operatorname{Ap}(F)=\dim\operatorname{Ap}(F_d)\). Then for all \(q\ge q_0(s,d)=O_d(s^{d-1})\) the algebra
\[
         \operatorname{Ap}\!\left(F(Y)+\tfrac12\sum_{\nu=1}^q Z_\nu^2\right)
\]
is a flat limit of a curvilinear algebra with **fixed support**. This applies to every standard graded Artin Gorenstein algebra, compressed or not, and to its local lifts with unchanged length. The extra hypothesis for an inhomogeneous generator is essential to this proof; no general claim for length-increasing lifts is made. The number of variables can be taken to be the essential number \(s\) for a homogeneous core. Prior work on connected sums, ordinary smoothability, and already known small-cubic alignments is as credited in the companion; the result here is the fixed-support stabilization for arbitrary Hilbert functions in this scope.

## 1. Jets, relations and the residual pairing

Write \(h=d-1\), \(m=\lfloor d/2\rfloor\), and let \(a_i\ge2\) be the integers in the companion's §1: the sums \(A_\alpha=\sum_i\alpha_i a_i\) for \(|\alpha|\le h\) are distinct, and the intervals for different cardinalities are separated by a gap at least two. Put \(D=\max_i a_i=O_d(s^{d-1})\), \(\ell=\dim\operatorname{Ap}(F_d)\), \(q\ge2hD+3\), \(L=\ell+q\), and \(M=L-1\). Work over \(R=\mathbb C[u]_{(u)}\) and in \(B=\mathbb C[t]/t^{M+1}\) with \(\lambda=[t^M]\). Set the constant coefficient of \(F\) to zero by changing the dual generator by an invertible differential operator \(1-c\partial^\alpha\), \(|\alpha|=d\), which also leaves the proposed quadratic stabilizations unchanged.

Choose an even integer \(K>(2d+1)m^2\). Use
\[
 w_i(u)=t^{a_i}+\sum_{|\gamma|\le h} c_{i,\gamma} u^{K(h-|\gamma|)}t^{\,M-A_\gamma},
 \qquad
 \lambda(w(u)^\alpha)=u^{K(d-|\alpha|)}\partial^\alpha F(0)
 \quad(1\le|\alpha|\le d).
 \tag{1}
\]
As in the companion, two added terms vanish in every product, all pure leading products through length \(d\) lie below \(M\), and the independent equation for \(\alpha\) is \(\sum_i\alpha_i c_{i,\alpha-e_i}=\partial^\alpha F(0)\). For \(1\le j\le m\), let \(V_j(u)\) be the span, in \(U\otimes R=(\langle t,\ldots,t^{M-1}\rangle)\otimes R\), of length-\(j\) products of the \(w_i(u)\) with any \(t^M\) coefficient deleted. These products, across all \(j\le m\), are independent, with distinct leading orders. In particular write \(P(u)=\bigoplus_{j=1}^m V_j(u)\). The form \(\lambda(ab)\) on \(U\) is nondegenerate.

Let \(G_j\subset V_j(0)\) be the evaluation of \(\operatorname{Ann}(F_d)_j\) at \(w(0)\), followed by deletion of the top coefficient. For each basis vector \(g_{j,a}\) of \(G_j\) choose a polynomial \(f_{j,a}\in\operatorname{Ann}(F)\) with lowest homogeneous part \(f_{j,a,j}\) evaluating to \(g_{j,a}\). This is possible because the lowest-term ideal of \(\operatorname{Ann}(F)\) is contained in \(\operatorname{Ann}(F_d)\): the highest-degree term of a nonzero contraction by a lowest-degree operator could not be canceled. Their quotient lengths are equal by hypothesis, so the two homogeneous ideals coincide. We may take degree at most \(d\) for these lifts by discarding higher terms. Include a complement to \(G_j\) in the basis of each \(V_j(0)\); evaluate those same homogeneous polynomials at \(w(u)\) to obtain the corresponding \(R\)-basis of \(P(u)\).

Write \(D_P=\dim P(0)\), \(k=\sum_{j=1}^m\dim G_j\), and let \(b=0\) if \(d\) is odd or \(b=h_m(\operatorname{Ap}(F_d))\) if \(d\) is even. By (1) the restriction of \(\lambda(ab)\) to \(P(0)\) has rank \(b\): only the length-\(m\) block pairs at top for even \(d\). In particular \(G=\bigoplus_j G_j\) is contained in its radical. Also \(t\in P(0)^\perp\setminus P(0)\), by the same separated sum argument as in the companion: up to length \(m\), no \((d-1)\)-term sum equals one plus a sum of at most \(m-1\) terms.

Choose \(k\) high partners \(b_{j,a}(0)\in U\) whose restrictions to \(P(0)\) are the coordinate functionals dual to the selected \(G_j\)-basis, zero on all other chosen basis vectors, and additionally choose them orthogonal to \(t\). This is possible by nondegeneracy and \(t\notin P(0)\). By subtracting one half of their mutual Gram entries times the corresponding \(G\)-vectors, we may assume all pairings between high partners vanish, without changing these constraints. Thus \(G\) and the high partners make a nondegenerate hyperbolic \(2k\)-space. Let \(P^+\) be the span of \(P(0)\) and the high partners. Its radical has dimension \(D_P-b-k\): split off the hyperbolic space, leaving the restriction on the chosen complement to \(G\) in \(P(0)\), of rank \(b\). Consequently \((P^+)^\perp/\operatorname{rad}(P^+)\) is nondegenerate of dimension
\[
        L-2-(D_P+k)-(D_P-b-k)=L-2-2D_P+b.
\]
Choose a space of representatives for this quotient containing \(t\), and in it choose a basis \(z_\nu(0)\) with pairing \(\delta_{\mu\nu}\). This is possible because \(t\) is orthogonal to \(P^+\) but is not in its radical, the latter lying in \(P(0)\). These are the balanced variables.

There are exactly \(q\) extra variables, counting the \(k\) low variables corresponding to \(G\), their \(k\) high partners, and the balanced variables. Indeed \(D_P-k=\sum_{j=1}^m h_j(\operatorname{Ap}(F_d))\), and symmetry gives \(\ell=2+2(D_P-k)-b\). Lift \(b_{j,a}(0)\) and \(z_\nu(0)\) to vectors of \(U\otimes R\) with the same prescribed values on the moving basis of \(P(u)\) for the high partners, and zero values for balanced vectors. The equation matrix has full row rank modulo \(u\), so a unit minor lifts the solutions. Only the special values on \(t\) and the mutual special pairings are needed.

## 2. Weighted moments

Put \(\phi_u(x_i)=u^K w_i(u)\). The images of the extra coordinate generators, classified by their weights and natural degrees, are
\[
\begin{array}{c|c|c}
\text{generator}& \text{image}& \text{natural degree}\\ \hline
{\rm low}\ (j,a)&u^{-j^2} f_{j,a}(\phi_u(x))&j\\
{\rm high}\ (j,a)&u^{K(d-j)+j^2} b_{j,a}(u)&d-j\\
{\rm balanced}\ \nu&u^{Kd/2}z_\nu(u)&d/2 .
\end{array}
\]
The low images are regular, because \(f_{j,a}\) starts in degree \(j\) and \(Kj-j^2>0\). The extra \(u^{-j^2}\) lets the relation \(f_{j,a}\) vanish at the special fibre without forcing the low coordinate itself to be a polynomial in the old coordinates there. The \(x_i\) have natural degree \(1\). All images have zero \(t\)-constant, and a balanced generator has nonzero \(t\)-linear coefficient generically, since the special balanced span contains \(t\).

Pull back \(u^{-Kd}\lambda\) by these images. We check regularity and its special moments on every monomial. If its total natural degree \(n\) exceeds \(d\), then \(n\ge d+1/2\) and its \(u\)-exponent is at least \(K(n-d)-m^2 n>0\); every low variable can cost at most \(m^2\) per unit of natural degree, and higher terms in a low image only increase the exponent. Such a moment vanishes at the special point.

* With only \(x\)'s and low variables, the moment is \(u^{-\sum_i j_i^2}\) times the pure pullback moment of a product containing the chosen \(f_{j_i,a_i}\)'s. If there are no low variables, (1) gives the desired \(F\) moments. Otherwise the terms through ordinary degree \(d\) add up to zero because one factor annihilates \(F\). All remaining terms before the weight correction are divisible by \(u^K\). When \(n\le d\), the correction is at most \(d m^2<K\), so the moment is regular and vanishes at \(0\).
* With one high partner of index \(j\) and only \(x\)'s and low variables in the rest, let \(v\) be the total natural degree of that rest, so \(v\le j\) if \(n\le d\). Expanding the homogeneous parts of the chosen \(f\)'s, each term of actual rest degree \(e<j\) pairs to zero with the high partner, including the constant rest (the partner is in \(U\)). If \(e=j\), the remaining \(u\)-exponent is \(j^2-\sum_i j_i^2\ge0\), with equality only if the rest is a single low variable of index \(j\). This follows from superadditivity of squares and \(\sum_i j_i\le v\le j\); any \(x\) factor or second low factor makes the inequality strict. In the equality case the pairing is exactly the intended dual coordinate. Terms with \(e>j\) gain at least \(u^K\).
* For a single balanced variable with an \(x\)/low rest, terms of actual rest degree \(e\le m\) pair to zero, including the constant. Terms with \(e>m\) have positive \(u\)-exponent \(K(e-d/2)-\sum_i j_i^2\) when the total natural degree is at most \(d\), since \(e-d/2\ge1/2\) and \(K>2dm^2\). Two balanced variables by themselves give their chosen pairing at the special point.
* Two high partners, or one high partner and a balanced variable, have natural degree at least \(d\). At equality (which requires even \(d\) and high indices \(j=m\)) the exponent is strictly positive by the positive high correction. Three such variables already exceed \(d\); so do two plus any further factor. This covers all remaining interactions.

Thus the limiting moments consist exactly of \(F\), the hyperbolic low/high quadratic pairs, and the nondegenerate balanced quadratic form. Over \(\mathbb C\) their sum is equivalent by a linear change of extra variables to \(\frac12\sum_{\nu=1}^q Z_\nu^2\) in ordinary differentiation convention. The generic moment quotient is \(K_0[t]/t^L\), \(K_0=\mathbb C(u)\), since a coordinate has a nonzero linear term in \(t\); the special moment quotient has length \(\ell+q=L\), since derivatives in the extra variables contribute exactly \(q\) independent linear forms and the constant is already a derivative of \(F\). The unit-minor flatness argument in the companion's §1 now applies to the functional on the quotient by the length-th power of the origin ideal. This proves the claimed fixed-support alignment.
