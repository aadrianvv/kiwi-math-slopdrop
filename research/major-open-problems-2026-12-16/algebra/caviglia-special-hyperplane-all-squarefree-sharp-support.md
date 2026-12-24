# Exact support bound for a linear section of a squarefree monomial ideal

**Theorem.** Let \(S=k[x_1,\ldots,x_n]\) with its standard grading, let \(I\subsetneq S\) be squarefree monomial, \(r=\operatorname{reg}(S/I)\), and let \(L\ne0\) be a linear form supported on \(m\ge1\) variables in these monomial coordinates. Over every field,
\[
                 \operatorname{reg}(S/(I,L))\le\max\{r,mr-1\}.         \tag{1}
\]
For every \(r\ge1,m\ge1\) equality occurs, even with \(S/I\) Cohen–Macaulay. For squarefree quadratic \(I\), the additional flag geometry gives the stronger sharp \(r+\max(0,m-2)\) bound of [the companion](caviglia-special-hyperplane-regularity-unbounded-sharp-support.md).

This is a support-dependent refinement in a restricted class, not a new negative answer to Caviglia's unrestricted Problem 3.7. [Nguyen, Remark 7.9](https://arxiv.org/pdf/1311.2572#page=22) already gives a regularity-two determinantal ideal with arbitrarily large linear-section regularity. Neither (1) nor its sharpness for squarefree monomial ideals was located in targeted searches.

## 1. Annihilator regularity via a relative Koszul strand

Put \(R=k[\Delta]=S/I\). For each variable \(w\), write \(J_w=(0:_R w)\), a multigraded monomial submodule of \(R\). We first prove
\[
                               \operatorname{reg}_S J_w\le r.           \tag{2}
\]
If \(w=0\) in \(R\), this is immediate. Otherwise \(J_w\) is the relative face module for \((\Delta,\operatorname{st}_\Delta(w))\): a monomial of \(R\) is in \(J_w\) precisely when its support is in the first complex but not the closed star. For a squarefree multidegree with vertex set \(U\), the Koszul strand of \(J_w\) in homological degree \(i\) identifies with the relative simplicial **cochain** complex in degree \(|U|-i-1\) of
\[
                       (\Delta|_U,\ \operatorname{st}_\Delta(w)|_U).
\]
Indeed a Koszul subset is complementary in \(U\) to the monomial's support, and its differential adds a vertex to this support, with the usual simplicial signs after a basis sign change. Nonsquarefree strands are acyclic: toggle a variable with multidegree at least two in the Koszul subset; the monomial support stays unchanged and this pairs the two copies by an isomorphism giving the elementary contraction. This is the same multigraded argument as in [Hochster's formula](https://sites.lsa.umich.edu/hochster/wp-content/uploads/sites/1337/2026/03/Cohen-Macaulay-Rings-Combinatorics-and-Simplicial-Complexes.pdf).

If \(w\in U\), the restricted star is a nonempty cone, and the relative reduced cohomology in degrees at least zero equals that of \(\Delta|_U\). If \(w\notin U\), write \(K=\operatorname{st}_\Delta(w)|_U\). The restriction \(\Delta|_{U\cup\{w\}}\) is obtained from \(\Delta|_U\) by attaching the cone \(w*K\) along \(K\). Attaching this cone identifies the relative reduced cohomology with the reduced cohomology of \(\Delta|_{U\cup\{w\}}\), also if \(K=\{\varnothing\}\) (use augmented chains). Thus in either case relative groups in degree at least \(r\) vanish by Hochster's formula for \(R\), establishing (2). For \(r=0\) the assertion (1) can also be seen directly: a squarefree monomial quotient of regularity zero is a polynomial ring on the surviving variables.

## 2. Intersections by multidegreewise tensor products

Write \(W=\operatorname{supp}(L)\). In the coordinate facet-prime decomposition of \(I\), a prime contains \(L\) exactly when it contains every variable in \(W\). In a facet domain a nonzero image of \(L\) has zero annihilator. Hence
\[
                     J=(0:_R L)=\bigcap_{w\in W}J_w.
\]
There are no cancellations to account for in this step because the primary decomposition here is a reduced intersection of the coordinate primes.

For multigraded modules \(A_1,\ldots,A_m\), define the multidegreewise tensor by taking \(\bigotimes_{i=1}^m(A_i)_\alpha\) over \(k\) at each common multidegree \(\alpha\), with each \(x_j\) acting simultaneously on all tensor factors. In particular multidegreewise tensor of free shifts \(S(-a_i)\) is \(S(-\bigvee_i a_i)\), with coordinatewise maximum: use monomial bases in each common nonzero component. Taking the total multidegreewise tensor of multigraded free resolutions gives a free resolution of the multidegreewise tensor, because in each multidegree this is just a tensor of complexes of vector spaces, exact off degree zero by Künneth. A summand so produced from homological degrees \(i_1,\ldots,i_m\) satisfies
\[
                |\bigvee_j a_j|-\sum_j i_j
                        \le \sum_j(|a_j|-i_j).
\]
Each homogeneous multidegree of each \(J_w\subset R\) is zero or the span of the same single monomial. Therefore their multidegreewise tensor is naturally their intersection: send the tensor of copies of that monomial to the monomial itself. This respects multiplication, including when a product vanishes. It follows from (2) that \(\operatorname{reg} J\le mr\) (and more precisely it is at most \(\sum_{w\in W}\operatorname{reg} J_w\) if all are nonzero). If some \(J_w=0\), then \(J=0\) and there is no bound to check for it.

Now \(S/(I:L)=R/J\) has regularity at most \(\max(r,mr-1)\) by the quotient exact sequence. The multiplication sequence \(0\to S/(I:L)(-1)\to R\to S/(I,L)\to0\) gives (1).

## 3. Sharpness with shellable examples

For \(m\ge2\) take disjoint variable sets \(X_1,\ldots,X_m\), each of size \(r\), let \(P_i=\prod_{x\in X_i}x\), and add variables \(w_1,\ldots,w_m\). Use
\[
                    I=(w_iw_j:i<j)+(w_i P_i:1\le i\le m),
                   \qquad L=\sum_i w_i.
\]
Write \(X=\bigcup X_i\). The Stanley–Reisner complex consists of the full simplex on \(X\) together with \(w_i*D_i\), where \(D_i\) is the boundary of the simplex on \(X_i\) joined with the full simplex on \(X\setminus X_i\). This is pure and shellable: start with \(X\) and append the facets \(w_i\cup(X\setminus\{x\})\), \(x\in X_i\), grouped by \(i\). A new facet meets the base in its pure ridge \(X\setminus\{x\}\); its intersections with previous facets in the same \(i\)-group are ridges \(w_i\cup(X\setminus\{x,x'\})\), and intersections from other groups are contained in the base ridge. Thus the ring is Cohen–Macaulay over \(k\).

On any induced restriction, the base remains a simplex and the off-base simplicial chains of the different apex cones are disjoint, with no differentials between cones after taking relative chains. The reduced homology of an attached cone relative to its base is the reduced homology of the restricted \(D_i\) shifted by one. Every restriction of \(D_i\) is a simplex, a cone, or the boundary simplex on \(X_i\); only the last can have homology in degree \(r-2\). Thus the regularity of \(S/I\) is at most \(r\). The restriction to \(X_i\cup\{w_i\}\) is the boundary of a simplex on \(r+1\) vertices, proving equality by Hochster.

The sole face not covered by an apex facet is the full face \(X\). Therefore \(I:L=I+(P_1\cdots P_m)\) and \(I:(P_1\cdots P_m)=(w_1,\ldots,w_m)\). Multiplication by the product gives \(0\to k[X] (-mr)\to S/I\to S/(I:L)\to0\). Since \(mr>r\), the exact-sequence inequalities give \(\operatorname{reg} S/(I:L)=mr-1\). Multiplication by \(L\) then gives the same \(mr-1\) for the section quotient. For \(m=1\), add a free variable to a squarefree complete intersection of \(r\) disjoint quadrics and cut by the free variable; its regularity remains \(r\).