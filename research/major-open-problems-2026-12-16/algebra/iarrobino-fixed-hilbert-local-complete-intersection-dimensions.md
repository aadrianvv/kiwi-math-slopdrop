# Fixed-Hilbert-function dimensions for ordinary local complete intersections

Research manuscript, 19 December 2026 UTC. [Jelisiejew–Masuti–Rossi, p. 3](https://arxiv.org/pdf/2202.04021#page=3) attribute to Iarrobino the problem of finding the dimension of the family of local complete intersections of a given Hilbert function. Their reference is A. Iarrobino, *Deforming complete intersection Artin algebras*, Proc. Sympos. Pure Math. 40, Part 1 (1983), 593–608. We determine that dimension on a specified ordinary-tangent stratum. In particular this gives the dimension of the relatively open locus with a reduced tangent pencil for a given Hilbert vector starting with \((1,3,4)\). We do not determine the dimension of the entire fixed-Hilbert-function locus or prove density of the ordinary locus.

## 1. Embedded strata and exact dimensions

Work over an algebraically closed field \(K\), in the fixed ambient ring \(R=K[[x_1,\ldots,x_n]]\) with maximal ideal \(\mathfrak m\), \(n\ge2\). The objects parametrized are **embedded ideals** at the fixed origin, as in the punctual Hilbert scheme; neither coordinate changes nor abstract algebra isomorphisms are quotiented out. Fix degrees \(2\le d_1\le\cdots\le d_{n-1}\le c\). Consider ideals admitting generators \(f_1,\ldots,f_{n-1},h\), with \(f_i\) of order \(d_i\), whose leading forms are a regular sequence cutting a reduced projective set \(Z\) of \(N=\prod_i d_i\) points, and with \(h\) representable in \(\mathfrak m^c\). Require the evaluation flags of \(Z\) to be uniform: on every subset \(U\subset Z\), the rank of the evaluation of degree \(j\) forms is \(\min(r_j,|U|)\), where \(r_j\) is the degree-\(j\) Hilbert function of the graded curve cut by the leading forms. This condition is independent of the affine normalizations used in evaluating forms. Assume the leading-form locus is nonempty. This holds for arbitrary degrees in characteristic zero (general complete intersections of points), and for the conic family in every characteristic, as in the [ordinary-tangent Hilbert-profile theorem](iarrobino-local-complete-intersection-ordinary-tangent-hilbert-profiles.md).

For a realized Hilbert vector \(H\), write \(\ell=\sum_q H(q)\) and denote the above stratum of ideals by \(\mathcal S_{H,\mathbf d,c}\). Put \(b_s=\min\{j:r_j\ge s\}\), \(1\le s\le N\), and \(\rho=b_N=\sum_i(d_i-1)\). The Hilbert-profile theorem gives the unique increasing list of branch orders \(\nu_{(s)}\) compatible with \(H\):
\[
 H(q)=\sum_{s=1}^N{\bf1}_{b_s\le q<b_s+\nu_{(s)}}.
\]
In particular \(\ell=\sum_s\nu_{(s)}\), \(\min\nu\ge c\), and \(H(q)=r_q\) for \(q<c\). Define the mixed valuation codimension
\[
 P(\nu)=\sum_{j\ge0}\min(r_j,\#\{s:\nu_s>j\})
       =\sum_{s=1}^N(\nu_{(N+1-s)}-b_s)_+.
\]
Indeed, if \(B=R/(f_1,\dots,f_{n-1})\) and \(V(\nu)\subset B\) requires the \(s\)-th branch order to be at least \(\nu_s\), then \(\dim_K B/V(\nu)=P(\nu)\) by the mixed-cut formula in the same theorem. Sorting the orders decreasingly gives the second expression by summing indicators over \(j\).

**Dimension formula.** The nonempty stratum is constructible, and
\[
 \boxed{\quad\dim\mathcal S_{H,\mathbf d,c}
   =n\ell-P(\nu)-\sum_{i=1}^{n-1}\sum_{j<d_i}r_j.\quad}                 \tag{1}
\]
If \(\min\nu\ge\rho\), this simplifies to
\[
 \dim\mathcal S_{H,\mathbf d,c}
   =(n-1)\ell+\frac{N\rho}{2}-\sum_{i=1}^{n-1}\sum_{j<d_i}r_j.          \tag{2}
\]
Here \(P(\nu)=\ell-\sum_s b_s\), and \(\sum_s b_s=N\rho/2\) by symmetry of the numerator \(\prod_i(1+z+\cdots+z^{d_i-1})\) of the curve's Hilbert series. The stratum depends only on the multiset of the first \(n-1\) degrees, not their order. For fixed \(\mathbf d,H\), changing \(c\) anywhere in \([\max_i d_i,\min_s\nu_s]\) leaves the stratum unchanged: the order of the class of \(h\) in \(B\) equals its minimum branch order, and a representative of that order can be chosen by adding an element of \((f_1,\ldots,f_{n-1})\). Different multisets \(\mathbf d\) specify potentially different, not necessarily disjoint, strata.

## 2. Finite-jet parameter count

Take \(Q>2\ell+\sum_i d_i\), let \(R_Q=R/\mathfrak m^Q\), and set \(D_Q(a)=\dim_K(\mathfrak m^a/\mathfrak m^Q)\). All variations can be done in \(R_Q\). In fact length \(\ell\) ideals contain \(\mathfrak m^\ell\), so \(\mathfrak m^Q\subset \mathfrak m I\); generation modulo \(\mathfrak m^Q\) is equivalent by Nakayama to generation by any representatives. The branch conditions also use only these jets: in a blow-up chart \(x_1=t\) nonzero on the tangent directions, substitute \(x_i=t y_i\) and divide each \(f_i\) by \(t^{d_i}\). The implicit recursion for the branch coordinates through any index \(v\le\max_s\nu_s\) uses only terms of the \(f_i\) through degree \(d_i+v\).

The space of ordered admissible \(f_i\) jets is a nonempty open subset of \(\prod_i\mathfrak m^{d_i}/\mathfrak m^Q\). Regularity and reducedness of the projective intersection are open. Over that open set the points vary in a finite étale family, and one can check the finitely many uniform-rank conditions on its finite covers by subsets; the images of their closed rank-failure loci are closed. For the branch-order conditions, cover this leading-form space by finitely many charts for common \(t\), and on each pass to the finite étale cover ordering all tangent points. The implicit recursion then has regular coefficients on each chart: its linear equation for every new branch coefficient is solved with the same invertible tangent Jacobian. Thus for each assignment of the \(\nu_s\) to the labels, the vanishing requirements are linear equations in the \(h\)-jet with regular coefficients.

Strictness of the order filtration on \(B\) gives \(V(\nu)\subset\mathfrak m_B^c\). The vanishing requirements have constant rank \(P(\nu)-\sum_{j<c}r_j\) on \(\mathfrak m^c/\mathfrak m^Q\), by the mixed-cut formula and surjectivity onto \(\mathfrak m_B^c/\mathfrak m_B^Q\). Exact branch orders are the open condition that the leading coefficient on each branch is nonzero. They occur for every admissible \(f\)-tuple and every assignment of \(\nu\), by the realization part of the Hilbert-profile theorem. The parameter space of tuples with unordered list \(\nu\) is therefore constructible (descend the finite set of labeled conditions); its dimension is
\[
 \sum_i D_Q(d_i)+D_Q(c)+\sum_{j<c}r_j-P(\nu).                         \tag{3}
\]
Equivalently each labeled piece on the finite cover is an open part of the indicated constant-rank kernel bundle, with nonempty fiber over every base point.

The map to ideals in \(R_Q\) is the Grassmannian map taking the span of all products of each tuple entry with a monomial basis of \(R_Q\). On the parameter locus the span has constant dimension \(\dim R_Q-\ell\), so its image is constructible. Fix a resulting ideal \(I\) and let \(\bar I=I/\mathfrak m^Q\). Its fiber consists precisely of the nonempty open subset of
\[
 \prod_i \bigl(\bar I\cap(\mathfrak m^{d_i}/\mathfrak m^Q)\bigr)
 \ \times\ \bigl(\bar I\cap(\mathfrak m^c/\mathfrak m^Q)\bigr)         \tag{4}
\]
imposing exact initial orders on the \(f_i\), the reduced regular uniform leading configuration, and generation of \(I\). The last condition is open since the \(n\) entries must span \(I/\mathfrak m I\). There is **no additional order constraint in this fiber**: for any such generating tuple, \(R/I\) already has Hilbert vector \(H\), so the Hilbert-profile theorem for its new ordinary curve forces the same *unordered* branch-order list \(\nu\). This is why the labeled conditions were united before counting fibers. For a degree bound \(a\), the corresponding factor in (4) has dimension
\[
 D_Q(a)-\ell+\sum_{j<a}H(j).
\]
Subtract the constant fiber dimension from (3) and use \(H(j)=r_j\) for \(j<c\). This proves (1).

## 3. The relatively open \(h_2=4\) locus

Take \(n=3,d_1=d_2=2,c=3\) and \(H\) starting with \((1,3,4)\). An embedded ideal of this Hilbert function has a canonical two-dimensional quadratic initial space \((I+\mathfrak m^3)/\mathfrak m^3\subset\mathfrak m^2/\mathfrak m^3\). On the fixed-\(H\) locus this varies by the constant-rank Grassmannian map. The condition that its two quadrics cut four distinct projective points is a Zariski-open condition on the pencil. It implies regularity, and no three of the points are collinear: restricting both quadrics to a line through three points would give a common line component. This gives uniform flags in degrees zero and one; in degree two and afterward the full rank four gives uniformity. The ranks are \((1,3,4,4,\dots)\).

For a complete-intersection ideal with this open condition, lift a basis of its initial pencil to \(f_1,f_2\). They are independent in \(I/\mathfrak m I\) since \(I\subset\mathfrak m^2\). Complete them to a minimal generating triple, and subtract a constant combination of the first two from the third to put it in \(\mathfrak m^3\). Conversely every ideal counted in (1) with these degrees has this condition. Thus this is exactly a relatively open locus in the fixed-\(H\) embedded complete-intersection locus, not just a constructible parametrized family. If it is nonempty, its dimension is
\[
                         2\ell-4.
\]
Here \(\rho=2\), \(N=4\), and the last sum in (2) is \(2(1+3)=8\). For example \(H=(1,3,4,3,1)\) has \(\ell=12\) and the locus has dimension \(20\). Nonemptiness for \(H\) is exactly the ordinary profile formula with \((b_s)=(0,1,1,2)\) and all four branch orders at least three. No relative-openness claim is needed for arbitrary \(\mathbf d\) in (1).

## 4. Fixed-curve fibers

On a *fixed* such embedded curve \(B\), the locus of embedded principal ideals \(hB\) with a specified admissible labeled list \(\nu\) is irreducible of dimension \(\ell-P(\nu)\). Indeed the exact orders cut out a nonempty open part of \(V(\nu)/\mathfrak m_B^Q\); over a principal ideal in the image the generators are the nonempty open subset of \(hB/\mathfrak m_B^Q\) generating that ideal. These have dimension \(\dim_K B/\mathfrak m_B^Q-\ell\), giving the difference. With \(H\) fixed, each distinct labeling is a relatively closed subset of the fixed-curve section locus: the lower bounds on branch orders require containment of an ideal in linear branch-jet vanishing spaces; the sum of the orders is already the fixed length \(\ell\), so every lower bound must be exact. Finitely many such strata partition the locus, hence they are also relatively open and are its irreducible components. In particular there are \(N!/\prod_v m_v!\) such components, where \(m_v\) is the multiplicity of the order \(v\) in the list. This is a fixed-curve assertion, not a component count for the varying-curve stratum.
