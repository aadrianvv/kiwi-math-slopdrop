# The power-cost affine count for every finite centered intersection

Independently checked companion to the sharp cyclic result in “Sharp power-cost affine intersection counts, and counterexamples to De March’s 2018 cardinality claim.” The noncyclic reduction below is due to the independent review by Surface. No nondegeneracy assumption is imposed in the finite result.

## 1. Exact statement

For \(d\ge1\), \(p\in(1,\infty)\setminus\{2\}\), a real \(d\times d\) matrix \(H\), and \(b\in\mathbb R^d\), put
\[
S=\{y: |y|^{p-2}y=Hy+b\},\quad
m=\begin{cases}(2-p)^{-1},&p<2,\\1+(p-2)^{-1},&p>2.\end{cases}
\]
If \(S\) is finite and \(0\in\operatorname{int}\operatorname{conv}S\), the sharp universal bound is
\[
|S|\le 2d+1+2\min\{d-1,\lceil m\rceil-2\}. \tag{1}
\]
The cyclic examples in the companion attain it. This removes cyclicity for the upper bound on finite intersections. Infinite intersections are possible: the proof describes exactly where the spherical fibers can lie, but does not assign them actual finite cardinality. The matrix \(H\) corresponds to the affine-gradient problem of [De March, arXiv:1805.09469v2, Theorems 2.20 and 2.22](https://arxiv.org/pdf/1805.09469v2#page=14) by \(A(y)=-p(Hy+b)\). His resolvent/degenerate-sphere description is antecedent; the addition is the sharp count with the corrected Descartes bound even when \(b\) is noncyclic.

## 2. Noncyclic reduction without inverting at an actual pole

If \(b=0\), the solution at zero always exists. Every nonzero solution belongs to the eigenspace \(E_t=\ker(tI-H)\) of a positive real eigenvalue \(t\), and its radius in that eigenspace is \(t^{1/(p-2)}\). If \(S\) is finite, every such \(E_t\) is one-dimensional, each giving two points. There are at most \(d\) such spaces, so \(|S|\le2d+1\), enough for (1).

Suppose \(b\ne0\), and let \(W=\operatorname{span}\{H^j b:j\ge0\}\), \(k=\dim W\). The restriction \(H_W\) has cyclic vector \(b\). Every solution is nonzero and has parameter \(t=|y|^{p-2}>0\), with \((tI-H)y=b\). Given a finite positive-weight convex combination \(\sum_j w_j y_j=0\), combine equal parameter values by taking their weighted mean vector (it still satisfies the linear equation at that \(t\)). Now the represented parameters \(0<t_1<\dots<t_q\) are distinct and \(\sum_jw_j=1\). Multiplying the convex combination by \(\prod_j(t_jI-H)\), without assuming any of those factors invertible on \(\mathbb R^d\) or \(W\), gives
\[
K(H)b=0,\qquad K(z)=\sum_j w_j\prod_{r\ne j}(t_r-z).
\]
The minimal polynomial of \(H_W\) divides \(K\) by cyclicity. Since \(\sum_j w_j/(t_j-z)\) increases from \(-\infty\) to \(+\infty\) on each successive parameter gap, \(K\) has exactly \(q-1\) simple positive zeros strictly in those gaps. It does not vanish at any represented \(t_j\). So \(H_W\) has \(k\) distinct positive eigenvalues. Moreover, **no individual solution can have parameter in the spectrum of \(H_W\)**: any particular solution \(y\) can be included with positive weight in such a convex combination, since a sufficiently small \(-\eta y\) belongs to \(\operatorname{conv} S\). Combining coincident parameters preserves the positive weight at its parameter.

For each possible actual \(t\), let \(y_W(t)=(tI-H_W)^{-1}b\). Every solution of the ambient linear equation belongs to \(y_W(t)+E_t\). The solutions lying in \(W\) are exactly the ordinary resolvent roots \(y_W(t)\) with the required radius. There are at most \(2k+1+2\min\{k-1,\lceil m\rceil-2\}\) of those, by the Descartes upper bound in the main note: that bound only uses simple positive poles and cyclicity, not centering within \(W\). For \(p>2\) its reciprocal substitution can be made on \(W\) because \(H_W\) is invertible, regardless of the ambient matrix.

All additional points occur at positive eigenvalues \(t\notin\operatorname{spec}H_W\) of the ambient matrix. At each such value they are on the intersection of \(y_W(t)+E_t\) with the Euclidean sphere of radius \(t^{1/(p-2)}\); this is empty, a singleton, or a sphere in that affine space, in the last case with positive radius. If the total intersection is finite, each such fiber gives at most two points (whether or not \(y_W(t)\) itself was already counted). The images of these \(E_t\)'s in \(\mathbb R^d/W\) are injective and independent over distinct \(t\): a nonzero vector in \(E_t\cap W\) would make \(t\) an eigenvalue of \(H_W\), and the quotient images lie in distinct eigenspaces of the induced map. Hence \(\sum_t\dim E_t\le d-k\), and in particular there are at most \(2(d-k)\) additional points. Adding the bounds and using monotonicity of \(\min\{k-1,\lceil m\rceil-2\}\) in \(k\) proves (1). The finite hypothesis was needed only to bound the count of points per exceptional sphere. No claim about cardinality of an infinite intersection or regularity of arbitrary optimizing kernels follows.

Two useful consequences are intrinsic. If \(0\in\operatorname{ri}\operatorname{conv}S\), write \(U=\operatorname{span}S\) and first restrict the problem to \(U\). Indeed, averaging the equation over a centered convex combination gives \(b\in U\), so the equation for every \(y\in S\) gives \(Hy\in U\); linearity now gives \(HU\subset U\). The restriction has the same solution set, and (1) holds with \(d=\dim U\) if \(d\ge1\). If \(U=\{0\}\), there is just the point zero. Further, for an infinite centered intersection the same dimension bound controls the number of isolated points: every positive-dimensional exceptional sphere contributes no isolated point, and the remaining exceptional fibers contribute at most two each. For \(b=0\) the same argument applies to eigenspheres, counting zero separately.

## 3. A separate Choquet-boundary failure in the same explicit example

The planar rational example from the main note at \(p=14/9\) also refutes the final nearest-point-deletion clause of [De March, Proposition 2.28, p. 17](https://arxiv.org/pdf/1805.09469v2#page=17). That clause states, in particular, that in the range \(1<p<8/5\) if a centered set \(S_0\) of intersections is not contained in its extreme boundary, then removing its unique point nearest \(x_0\) leaves a set consisting of extreme points of its closed convex hull. Our example has seven simple roots, with four in its last pole interval. Select three roots \(t_0<t_1<t_2\) interlacing the two poles, using the earliest root in the last interval for \(t_2\). These points form a strict enclosing triangle.

More generally, for \(d+1\) such interlacing roots, let \(L_j(t)\) be their ordinary Lagrange interpolation coefficients. Both \(P(t)=\det(tI-H)\) and \(P(t)y(t)=\operatorname{adj}(tI-H)b\) have degree at most \(d\), with interpolation applied componentwise to the vector. Thus
\[
y(t)=\sum_{j=0}^d \frac{L_j(t)P(t_j)}{P(t)}y(t_j),\qquad
\sum_{j=0}^d \frac{L_j(t)P(t_j)}{P(t)}=1.
\]
For \(t>t_d\) every displayed coefficient is strictly positive: \(P(t)>0\), and \(L_j(t)\) and \(P(t_j)\) both have sign \((-1)^{d-j}\). The remaining three points of the last interval in the planar example are therefore strictly inside the chosen triangle. As \(p<2\), the unique nearest point is the **largest** root's point. Deleting it leaves the enclosing triangle and two strictly interior points. This assertion concerns the actual finite intersection; it does not use a convention about multiplicity or a limiting nonsimple root.
