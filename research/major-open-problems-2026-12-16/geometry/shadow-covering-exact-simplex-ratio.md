# The exact maximum volume that a simplex can hide

Research draft, 17 December 2026. In [Chen–Khovanova–Klain, *Volume bounds for shadow covering*](https://arxiv.org/abs/1109.1619), Trans. Amer. Math. Soc. **366** (2014), 1163–1177, Theorem 4.3 bounds the volume ratio by \(n/(n-1)\) when the covering body is a simplex. Section 7, near equation (7.3) in the journal (equation (14) in the arXiv version), conjectures that the unrestricted three-dimensional maximum is approximately \(1.1634\), attained by their displayed Minkowski combination of a tetrahedron with its scaled reflection. We determine the exact optimum **over all bodies hidden by a fixed simplex**, in every dimension, and in particular disprove that specific global numerical conjecture in dimension three. This does not resolve the separate conjectural bound \(n/(n-1)\) for arbitrary covering bodies, or whether a simplex is globally optimal as covering body.

**Theorem.** Let \(L\) be a full-dimensional \(n\)-simplex (\(n\ge2\)). Among all compact convex \(K\) such that every orthogonal hyperplane projection of \(L\) contains a translate of the corresponding projection of \(K\), the maximum of \(\operatorname{vol}(K)/\operatorname{vol}(L)\) is
\[
 c_n^\Delta=\frac{n}{n-1}
     \left(2-\left(\frac n{n+1}\right)^{1/(n-1)}\right)^{-(n-1)}.       \tag{1}
\]
For each fixed \(L\), the maximizer is unique up to translation, and after an affine normalization is the pair-truncated simplex described below. When \(n=2\) this is the already known constant \(3/2\). When \(n=3\) it is \(\frac 32(2-\sqrt3/2)^{-2}\approx1.166499638\), strictly greater than the authors' proposed \(\approx1.1634\). Indeed their specific body can be enlarged strictly while retaining all the required projection inclusions.

Focused searches for the paper's title, \(\approx1.1634\) conjecture, tetrahedral counterexamples, and sharp fixed-simplex volume bounds did not locate this exact formula or refutation. The explicit asymmetry-based feasible Minkowski combination and the affine invariance are already in Chen–Khovanova–Klain. [C. Chen, *Maximizing Volume Ratios for Shadow Covering by Tetrahedra*, arXiv:1201.2580](https://arxiv.org/abs/1201.2580) treats two restricted Minkowski interpolation families, obtains the proposed ratio 1.1633587 in its Theorem 2, and in its Conjecture 1 suggests that the simplex/reflection interpolation is optimal in every dimension. Our enlargement disproves this specified optimality for every \(n\ge3\), within the fixed-simplex class already. Only the exact improvement, optimizer and refutation are asserted here.

## 1. The enlargement visible to no projected simplex facet

Put \(m=n+1\), work in \(H=\{x\in\mathbb R^m:\sum_i x_i=0\}\), and normalize the covering simplex to
\[
                 L=\{x\in H:\ x_i\ge-1/m\ \forall i\}.
\]
This loses no scope: projection containment in a direction \(u\ne0\) is equivalent to containment up to translation after adding the line \(\mathbb Ru\) to the covering body, so the complete collection of conditions is affine invariant.

For \(u\in H\setminus0\), let \(P\), \(N\) and \(Z\) index its positive, negative and zero entries. For \(x\in H\), there is a \(\lambda\in\mathbb R\) with \(x+\lambda u\in L\) if and only if
\[
 \begin{split}
 &x_i\ge -1/m &&(i\in Z),\\
 &\frac{x_i+1/m}{u_i}+\frac{x_j+1/m}{-u_j}\ge0
                    &&(i\in P,\ j\in N).
 \end{split}                                                        \tag{2}
\]
Indeed these are exactly the compatibility of every lower and upper bound on \(\lambda\) and the fixed zero-coordinate constraints. Thus for any translation vector, deciding containment inside the translated cylinder \(L+\mathbb Ru\) only uses support function values at nonpositive one- or two-coordinate vectors (restricted linearly to \(H\)).

For \(0\le\beta\le1\) let \(K_\beta=\beta L+(1-\beta)(-L/(n-1))\). It hides behind \(L\): for any \((n-1)\)-dimensional nondegenerate projected body \(Q\), a translate of \(-Q/(n-1)\) is contained in \(Q\) by the standard Minkowski asymmetry bound in dimension \(n-1\) (also [Chen–Khovanova–Klain, Proposition 2.3](https://arxiv.org/abs/1109.1619)); the Minkowski combination with \(Q\) retains this inclusion. Write
\[
 a=\frac{n-\beta}{(n-1)m},\qquad b=\frac{1+\beta}{m},\qquad
 C(a,b)=\{x\in H:x_i\ge-a,\ x_i+x_j\ge-b\ \ (i\ne j)\}.               \tag{3}
\]
These are the single and pair negative supports of \(K_\beta\). For any distinct \(i,j\), the supports \(-e_i\) and \(-(e_i+e_j)\) are attained at the **same** \(K_\beta\) point: in \(L\) choose a vertex other than \(i,j\) (so both coordinates take their minima) and in \(-L/(n-1)\) choose vertex \(i\). It follows that for \(s\ge t\ge0\) both \(K_\beta\) and \(C(a,b)\) have support value \((s-t)a+tb\) at \(-s e_i-t e_j\), by the two bounding inequalities and the common witness. Pair order can be swapped and the one-coordinate values are included by \(t=0\). Equation (2) now gives **the same translation witnesses** for the required inclusion of every projection of \(C(a,b)\).

If \(n\ge3\) and \(\beta<1\), \(C(a,b)\) strictly contains \(K_\beta\). The point with first coordinate \(n b/2\) and all others \(-b/2\) belongs to \(C(a,b)\) since \(b\le2a\). Its first coordinate exceeds \(h_{K_\beta}(e_1)\) by
\[
           \frac{1-\beta}{m}\left(\frac n2-\frac1{n-1}\right)>0 .
\]
Since \(K_\beta\) is full dimensional, the strict enlargement has strictly greater volume. In particular it improves the exact three-dimensional displayed candidate of the original paper, independently of comparing roundoff constants.

## 2. Why nothing larger can hide behind the simplex

Admissibility of \(K\) is preserved by Minkowski convex combinations: for each \(u\), combine the individual translating vectors, and use convexity of \(L+\mathbb Ru\). It is also preserved by every coordinate permutation. Minkowski-average over all permutations, obtaining a permutation invariant admissible body with volume at least the original by Brunn–Minkowski.

For permutation invariant \(K\), let \(a=h_K(-e_i)\), \(b=h_K(-e_i-e_j)\), independent of indices. In direction \(u=e_i-e_j\), (2) requires translation coordinates \(v_k\ge a-1/m\) for \(k\ne i,j\) and \(v_i+v_j\ge b-2/m\). Summing and using \(v\in H\) gives
\[
                         (n-1)a+b\le1.                           \tag{4}
\]
Also \(b\ge(n-1)a/n\): take a point with \(x_i=-a\); the average of its remaining coordinates is \(a/n\), so at least one pair involving \(i\) has sum at most \(-a+a/n\). Therefore \(a\le n/[(n-1)m]\). If \(a\le1/m\) then \(K\subset L\), with volume ratio \(\le1\). Otherwise define \(\beta=n-(n-1)m a\in[0,1)\). From (4) and the definition of support, \(K\subset C(a,1-(n-1)a)\), which is exactly the admissible shape (3) for this \(\beta\). Thus the compact one-parameter family in (3) gives the exact optimum. The same argument also covers every admissible interpolation shape \(uL+v(-L)\) with \(u,v\ge0\): its supports satisfy \((n-1)a+b=u+(n-1)v\), so (4) forces \(u+(n-1)v\le1\). Scaling to equality places it in the original family \(K_\beta\). For \(n\ge3\), every member except \(L\) is strictly dominated by its enlargement, and \(L\) itself is surpassed by the optimizer shown below.

## 3. Volume, exact maximizer and uniqueness

Translate coordinates by \(a\) to \(y_i=x_i+a\). Let \(t=ma-1\in[0,1/(n-1)]\). The new body is
\[
          \sum_i y_i=1+t,\qquad y_i\ge0,\qquad y_i+y_j\ge t.
\]
Either all coordinates are at least \(t/2\), or exactly one is below it. The first part is a translated simplex of volume ratio \((1-(n-1)t/2)^n\). In the second part, fixing the exceptional coordinate \(v\in[0,t/2)\), the other \(n\) coordinates are each at least \(t-v\), and after shifting have nonnegative sum \(1-(n-1)t+(n-1)v\). In Euclidean \(n\)-volume on the sum hyperplane, normalized relative to \(L\), the slice Jacobian gives density \(n(1-(n-1)t+(n-1)v)^{n-1}\,dv\). To see its normalization without a coordinate convention, for the standard simplex \(\sum y_i=S,\ y_i\ge0\), the volume above \(y_1=v\) is proportional to \((S-v)^n\) by translating and scaling; its slice density is \(n(S-v)^{n-1}\), which has the same Jacobian as the translated slice here. The \(m\) choices of the exceptional coordinate have disjoint interiors.

Setting \(z=(n-1)t\in[0,1]\), the volume ratio is therefore
\[
              F_n(z)=\frac{2n}{n-1}(1-z/2)^n
                      -\frac{n+1}{n-1}(1-z)^n.                    \tag{5}
\]
Its derivative has the sign of \((n+1)(1-z)^{n-1}-n(1-z/2)^{n-1}\). The ratio \((1-z)/(1-z/2)\) decreases strictly from 1 to 0, so there is a unique interior maximum, at
\[
 \frac{1-z}{1-z/2}=r_n=\left(\frac n{n+1}\right)^{1/(n-1)}.
\]
Here \(1-z/2=(2-r_n)^{-1}\) and \((n+1)r_n^n=n r_n\), giving (1). The maximum exceeds 1 since \(F_n(0)=1\) and the initial derivative is positive. For a permutation invariant optimizer, containment from §2 in the maximizing \(C\) and equality of positive volumes force equality of the bodies. For any optimizer before averaging, equality in the Brunn–Minkowski permutation average forces all permuted copies to be translates (the full-dimensional summands have equal volume, so all homothety factors are 1). Center their centroids at the origin to obtain invariance, and the preceding argument applies. This proves uniqueness up to translation and completes the fixed-simplex theorem.