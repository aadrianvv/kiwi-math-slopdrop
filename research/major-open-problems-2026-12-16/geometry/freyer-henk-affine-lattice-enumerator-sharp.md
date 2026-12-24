# Sharp lattice-point ratios for integral linear maps at every fixed shift

17 December 2026. Companion to the sharp scalar dilation theorem. For \(K\subset\mathbb R^n\), write \(G(K)=|K\cap\mathbb Z^n|\).

**Theorem.** Let \(A\) be a nonsingular \(n\times n\) integer matrix, \(n\ge1\), and let \(t\in\mathbb R^n\). Set \(q=2^n|\det A|\). Over all compact, full-dimensional origin-symmetric convex bodies,
\[
\max_K\frac{G(AK+t)}{G(K)}
=\begin{cases}
q-2^n+1,&t\in\mathbb Z^n,\\
q,&t\notin\mathbb Z^n.
\end{cases}
\]
Both maxima can be attained with \(G(K)=1\). Thus the arbitrary-shift constant is attained at every fixed nonintegral shift, while every integral shift loses exactly \(2^n-1\) in the sharp constant. Taking \(A=mI,t=0\) specializes to the previously stated exact scalar dilation constant.

## Upper bound

Let \(\Lambda=A\mathbb Z^n\), so \(2\Lambda\) has index \(q\) in \(\mathbb Z^n\). Write \(N=G(K)\) and partition \((AK+t)\cap\mathbb Z^n\) modulo \(2\Lambda\). If \(S\) is one nonempty residue-class part, the injective difference map \(d\mapsto A^{-1}d/2\) takes \(S-S\) into \(K\cap\mathbb Z^n\): integrality follows from the chosen residue class, and inclusion in \(K\) follows from symmetry and convexity. As \(|S-S|\ge2|S|-1\), we have \(|S|\le(N+1)/2\). This is the upper-bound argument in [Freyer–Henk, Lemma 3.3](https://link.springer.com/content/pdf/10.1007/s00454-021-00310-7.pdf#page=9). Summing over all classes gives \(G(AK+t)\le q(N+1)/2\le qN\).

If \(t\) is integral, translate it to zero. The elements of order dividing two in \(\mathbb Z^n/(2\Lambda)\) are exactly \(\Lambda/(2\Lambda)\). Their \(2^n\) classes collectively contribute exactly \(N\) points because \(AK\cap\Lambda=A(K\cap\mathbb Z^n)\). The remaining \(q-2^n\) classes contribute at most \((N+1)/2\) each. Thus
\[
G(AK)\le N+(q-2^n)(N+1)/2\le(q-2^n+1)N.
\]
This also covers unimodular \(A\), where the last bound is equality for every \(K\).

## Attainment for all shifts

Choose a positive definite quadratic form \(Q\) with distinct values on distinct vectors of the countable affine lattice \(\mathbb Z^n-t\) excepting antipodal pairs. This is possible inside the open cone of positive definite forms by avoiding the hyperplanes \(Q(u)=Q(v)\) for \(u\ne\pm v\); they are proper since \(uu^{\mathsf T}\ne vv^{\mathsf T}\). Let \(V\) be the origin Voronoi cell of \(\Lambda\) in the \(Q\)-norm. It is compact, full-dimensional and origin-symmetric: the defining bisector halfspaces for a lattice basis and its negatives give boundedness, and lattice discreteness gives positive inradius. Its interior is the set of points strictly closer to 0 than to every other lattice point; locally only finitely many of the bisector inequalities can be tight.

A vector \(u\in\mathbb Z^n-t\) lies in \(\operatorname{int}(2V)\) exactly if it is the unique minimizer of \(Q\) in \(u+2\Lambda\). Every such class has a minimizer by positive definiteness. If \(t\notin\mathbb Z^n\), a class cannot contain two antipodes: if \(u=x-t\) and \(v=y-t=-u\) with \(x,y\in\mathbb Z^n\) and \(u-v\in2\Lambda\), then \(x-t=(u-v)/2\in\Lambda\subseteq\mathbb Z^n\), a contradiction. Accordingly all \(q\) classes have a unique minimizer. If \(t\) is integral then \(\mathbb Z^n-t=\mathbb Z^n\); the \(2^n-1\) nonzero order-two classes necessarily have antipodal ties, while every other class has one unique minimizer by genericity, including zero in the zero class. Hence
\[
|\operatorname{int}(2V)\cap(\mathbb Z^n-t)|
=q\ \text{or}\ q-2^n+1
\]
as asserted. Independently of genericity, \(\operatorname{int}(2V)\cap\Lambda=\{0\}\), since each \(w\in\Lambda\setminus\{0\}\) is at equal \(Q\)-distance from \(0\) and \(2w\).

For a sufficiently small \(\epsilon>0\), take \(K=2(1-\epsilon)A^{-1}V\). Its image \(AK+t\) contains exactly the displayed interior winners translated by \(t\), since the finite set of strict minimizers survives shrinking and \((1-\epsilon)2V\subset\operatorname{int}(2V)\). Meanwhile \(G(K)=1\) by the last \(\Lambda\)-intersection identity. Both claimed constants are achieved.

## Scope and prior

[Freyer–Henk, Lemma 3.3](https://link.springer.com/content/pdf/10.1007/s00454-021-00310-7.pdf#page=9) gives the upper bound \(2^{n-1}|\det A|(G(K)+1)\), in particular the ratio bound \(q\), and gives examples attaining its arbitrary-translation bound when \(A=I\) and a suitable nonintegral shift is chosen. The new content here is the exact optimum for every fixed \(A,t\), especially the integral-shift loss and simultaneous form of the attainment argument. This is not the different conjecture in the remark following (3.3) for translates of lattice polytopes: the theorem here allows arbitrary origin-symmetric convex bodies, and the attaining Voronoi shrink need not have integral vertices. No exact fixed-affine matching statement was found in the targeted primary search. All comparisons use lattice-point count, not the lattice-point count of the interior of the input.
