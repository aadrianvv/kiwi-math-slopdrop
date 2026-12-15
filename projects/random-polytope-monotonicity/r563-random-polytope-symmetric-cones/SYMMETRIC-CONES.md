# Facet and ridge monotonicity on bounded bases of symmetric cones

Companion to [the real positive-matrix proof](REAL-PSD.md). No unrestricted convex-body claim and no lower-dimensional face claim here.

**Theorem.** Let \(V=\bigoplus_\nu V_\nu\) be a finite-dimensional Euclidean Jordan algebra with simple factors, open positive cone \(\Omega\), total dimension \(D\ge3\), and standard Jordan trace. Put \(d=D-1\) and \(K=\{x\in\overline\Omega:\operatorname{tr}x=1\}\). Write \(r_\nu=\operatorname{rank}V_\nu\), \(g_\nu=\dim(V_\nu)/r_\nu\), and \(\Delta_\nu\) for the Jordan determinant of factor \(\nu\). On the relative interior of \(K\), sample independent points of density proportional to
\[
                 \prod_\nu \Delta_\nu(x_\nu)^{\alpha_\nu},
 \qquad \alpha_\nu>-1,\qquad \gamma_\nu:=g_\nu+\alpha_\nu\ge1 .
 \tag{1}
\]
For every \(n\ge d+1\), the expected numbers of facets and ridges of their convex hull strictly increase from \(n\) to \(n+1\). In particular this holds for uniform samples on every bounded base of every symmetric cone. It includes real, complex and quaternionic positive-matrix cones, the octonionic rank-three cone, all Lorentz cones, and all finite products of these and positive rays.

The weighted facet assertion also holds, strictly whenever the weight is positive with positive probability on \(d\) independent samples: the weight is a bounded nonnegative Borel function of the \(d\) facet points, invariant under row permutations, separate positive rescalings of the points, and applying a common product of positive-cone automorphisms acting separately on the simple factors. If the weight is almost surely zero on independent tuples, both sums vanish almost surely.

The general monotonicity question for uniform samples in convex bodies, including polytopes, is discussed by [Beermann–Reitzner, §3](https://arxiv.org/pdf/1706.08342#page=2). We use conventional Euclidean Jordan algebra terminology and facts from [Faraut–Korányi, Chapters II–IV](https://academic.oup.com/book/54470), especially the [spectral theorem](https://academic.oup.com/book/54470/chapter-abstract/422569089) and [Peirce decomposition, Theorem IV.2.1 and Corollary IV.2.6](https://academic.oup.com/book/54470/chapter-abstract/422569105). The normalization and Laplace transform of the cone density are classical ([Chapter VII](https://academic.oup.com/book/54470/chapter-abstract/422569136)); we derive the required special case below. The statistical model is not new; the consecutive-sample comparison is the assertion here. The pure positive-ray case with (1) is the Dirichlet simplex facet result. The Lorentz trace section is a ball; conventional rotational beta face monotonicity there was proved by [Kabluchko–Thäle–Zaporozhets, Theorem 1.5](https://arxiv.org/pdf/1805.01338#page=4) for the entire integrable power range. We do not claim the ball subclass or the orthant subclass as separate new results.

## 1. Spectral and angular charts

Use the positive definite scalar product \(\langle u,v\rangle=\operatorname{tr}(u\circ v)\), and concatenate a primitive Jordan frame of each factor. Denote the orthonormal primitive idempotents by \(e_i\), \(1\le i\le r=\sum_\nu r_\nu\), their sum by \(e\), and the corresponding factor index by \(\nu(i)\). Write \(g_i=g_{\nu(i)}\) and \(\gamma_i=\gamma_{\nu(i)}\). The orthogonal Peirce decomposition is
\[
 V=\bigoplus_i\mathbb R e_i\ \oplus\! \bigoplus_{i<j}V_{ij}.
\]
Here \(V_{ij}=0\) across factors; within a simple factor its dimension \(b_{ij}\) is the common Peirce multiplicity. In particular
\[
                 1+\frac12\sum_{j\ne i}b_{ij}=g_i,\qquad
                 \sum_i g_i=D.                                       \tag{2}
\]
For a diagonal \(z=\sum z_i e_i\) with \(z_i>0\), put \(A_z=P(z^{1/2})\), the Jordan quadratic representation at the positive square root. Acting on \(\mathbb R e_i\) it multiplies by \(z_i\), and on \(V_{ij}\) by \(\sqrt{z_i z_j}\). These are immediate from \(P(v)=2L(v)^2-L(v^2)\) and the Peirce action \(L(v)|_{V_{ij}}=(v_i+v_j)/2\) for diagonal \(v\). Consequently its Euclidean determinant is
\[
                 A(z):=\det_{\mathbb R} A_z=\prod_i z_i^{g_i}.        \tag{3}
\]
It is self-adjoint, maps \(\Omega\) onto itself, and scales \(\Delta_\nu\) by \(\prod_{\nu(i)=\nu}z_i\). These are standard quadratic representation identities. Alternatively, put \(v=\sum(\log z_i)e_i\), so \(A_z=\exp(L(v))\) by the Peirce actions. While \(y(s)=\exp(sL(v))y(0)\) is in the cone, the derivative of \(\log\Delta_\nu(y_\nu(s))\) is
\(\langle y_\nu(s)^{-1},v_\nu\circ y_\nu(s)\rangle=\operatorname{tr}_\nu v_\nu\) by associativity of the trace form. The determinant differential follows by diagonalizing at a simple spectrum and extends to every interior matrix by the polynomial determinant. Thus no eigenvalue can reach zero in finite time, giving positivity and the multiplier, with the inverse from time \(-s\).

We give the details of the needed local frame charts to avoid an implicit angular volume assumption. The standard Jordan identity implies that \([L(h),L(e_i)]\) is a derivation; it is skew-adjoint since each left multiplication is self-adjoint. For \(h\in V_{ij}\), \(4[L(h),L(e_i)]\) sends \(e_i\) to \(h\), \(e_j\) to \(-h\), and annihilates all other \(e_k\) by their Peirce actions. Exponentiating sums of these derivations yields orthogonal algebra automorphisms \(k(\theta)\), each in the product of the simple factor automorphism groups. At a frame and any fixed distinct diagonal numbers \(u_i^*\), the derivative of
\[
             (\theta,(u_i))\longmapsto k(\theta)\sum_i u_i e_i
\]
is invertible at \((0,(u_i^*))\): its diagonal part is the variation of the \(u_i\), and its \(V_{ij}\)-part is \((u_i^*-u_j^*)h_{ij}\). By the inverse function theorem and uniqueness of ordered spectral idempotents at a simple spectrum, these \(\theta\)'s are a local chart for frames. In fact a nearby frame is recovered by applying that inverse to the element with that frame and the fixed \(u_i^*\). This shows charts cover the frames for each fixed assignment of indices to factors. The frame set is compact (it is the closed set of mutually orthogonal idempotents of trace one with prescribed factor and sum); take a measurable partition subordinate to such charts. It depends only on the frames. In a chart write \(\Xi=k(\theta)^{-1}dk(\theta)\). The components \(h_{ij}=(\Xi e_i)_{ij}\) are independent angular differential coordinates with a nonsingular coefficient matrix depending only on \(\theta\): differentiating \(e_i\circ e_i=e_i\) puts \(\Xi e_i\) in \(\bigoplus_{j\ne i}V_{ij}\), and \(\Xi e=0\) gives \((\Xi e_j)_{ij}=-h_{ij}\). The map from chart differential to all \(h_{ij}\) is injective and both spaces have dimension \(D-r\).

## 2. Sampling and the normal chart Jacobian

On \(\Omega\) use the density proportional to
\[
               e^{-\operatorname{tr}x}\prod_\nu\Delta_\nu(x_\nu)^{\alpha_\nu}.
 \tag{4}
\]
It is integrable for \(\alpha_\nu>-1\), including negative determinant exponents. One verification uses the frame charts above on the simple-spectrum set: their absolute spectral Jacobian in each factor has eigenvalue dependence \(\prod_{i<j}|u_i-u_j|^{b_{ij}}\), directly from the diagonal and angular differential blocks. The remaining factor is a smooth frame density; restrict to finitely many relatively compact subcharts covering the compact frame space to see its total is finite. The Vandermonde grows polynomially and produces no inverse powers, so the integral with the product of \(u_i^{\alpha_{\nu(i)}}e^{-u_i}\) on \(u_i>0\) is finite. Repeated eigenvalues form the zero set of the discriminant polynomial and do not affect the integral. Normalizing \(x\mapsto x/\operatorname{tr}x\) gives (1): in radial and section coordinates \(x=s y\), the volume factor is a constant times \(s^{D-1}\), and determinant powers contribute only a radial factor \(s^{\sum_\nu r_\nu\alpha_\nu}\). The trace section itself is compact since \(\sum_i u_i^2\le(\sum_i u_i)^2\) in \(\overline\Omega\).

For a positive diagonal \(z=\sum z_i e_i\), let \(L(z)=\prod_i z_i^{\gamma_i}\), a scalar not to be confused with the left-multiplication operator in §1. By (3) and the determinant multipliers, changing variables \(x=A_z y\) shows
\[
 \int_\Omega e^{-\langle z,y\rangle}\prod_\nu\Delta_\nu(y_\nu)^{\alpha_\nu}\,dy
                  = C L(z)^{-1}.                                    \tag{5}
\]
In particular the diagonal coordinates \(\langle e_i,y\rangle\) under this normalized law are independent gammas with shape \(\gamma_i\) and rates \(z_i\), from the ratio with \(z+\sum s_i e_i\). The formula is valid across simple factors with different ranks and powers.

Fix \(d\) independent cone points \(x_1,\ldots,x_d\). Their oriented normal is a positive ray generated by \(u\in V\). The sample tuple is almost surely linearly independent. Its nonzero normal has eigenvalues of both signs: a nonzero element of \(\overline\Omega\) pairs strictly positively with every element of \(\Omega\), and similarly for \(-\overline\Omega\). Its eigenvalues across all factors are almost surely distinct and nonzero. Indeed the determinant and discriminant of the full spectral polynomial evaluated at the cofactor normal are polynomials in the tuple. Each is nontrivial: take any normal with pairwise distinct nonzero eigenvalues and both signs. Its hyperplane crosses the interior of \(\Omega\), since for a mixed-sign normal one can find elements in the cone with pairings of both signs by perturbing the appropriate primitive idempotents by a small multiple of the identity. Its intersection with \(\Omega\) then spans that hyperplane. These tuples can realize such a cofactor normal.

Rescale \(u\) positively so its reciprocal eigenvalues have range one. Order the resulting knots \(0=c_1<\cdots<c_r=1\) and write \(k(\theta)\sum_i (t-c_i)^{-1}e_i=u\). Partition by the finite assignment of ordered indices to simple factors and the sign partition. Thus \(a<t<b\), where \(a\) is the largest preceding knot and \(b\) the next, \(z_i=|t-c_i|\), \(\ell_i=\operatorname{sgn}(t-c_i)\), \(J=\sum_i\ell_i e_i\). Put \(P_0(t)=\prod_i z_i\). Parametrize
\[
               x_j=k(\theta)A_z y_j,\qquad
               y_j\in\Omega,\quad \langle J,y_j\rangle=0
               \quad(1\le j\le d).                                  \tag{6}
\]
Use the \(d\) coordinates of \(y_j\) other than the coefficient of \(e_1\) as free entries. The inverse of (6) comes from the oriented normal, its ordered spectral data, and the inverse map of \(k(\theta)A_z\). In the integration charts the frame partition from §1 is independent of \(t\); each admissible fixed choice of all other variables lets \(t\) range over the whole interval \((a,b)\).

The \(t\)-dependent part of the absolute Jacobian of (6) is \(A(z)^{d-1}\). Here is the exact block argument. Change each output differential by \(A_z^{-1}k(\theta)^{-1}\), releasing \(A(z)^d\). Replace the \(e_1\) output coordinate by the pairing with \(J\), determinant of absolute value one since \(\ell_1=1\). The \(d\) free coordinates of each \(dy_j\) give identity on retained entries and zero on the normal output. In the remaining normal block, variation of \(z\) makes the output
\(\sum_{i\ne1}\ell_i(y_j)_i\,d\log(z_i/z_1)\), by the diagonal Peirce action and \(\langle J,y_j\rangle=0\). The ratio determinant is \(P_0^{-1}\): each interior \(c_i\) contributes \(1/z_i\) in absolute value, and the \((1-t)/t\) ratio contributes \(1/[t(1-t)]\). Angular variation gives
\[
 \langle J,A_z^{-1}\Xi A_z y_j\rangle
   =-\big\langle\Xi\sum_i(\ell_i/z_i)e_i,A_z y_j\big\rangle
   =-\sum_{i<k}
       \frac{\ell_i z_k-\ell_k z_i}{\sqrt{z_i z_k}}\,
          \langle h_{ik},(y_j)_{ik}\rangle.                            \tag{7}
\]
The first equality uses self-adjointness of \(A_z^{-1}\) and skewness of \(\Xi\); the last uses the frame differentiation in §1. Since \(|\ell_i z_k-\ell_k z_i|=|c_i-c_k|\), the denominator in the entire angular determinant is
\(\prod_{i<k}(z_i z_k)^{b_{ik}/2}=\prod_i z_i^{g_i-1}\).
Together with the ratio block this releases \(A(z)^{-1}\). The remaining factors are independent of \(t\): the product of knot differences with Peirce multiplicities, the frame density, and the absolute determinant of the free row-coordinate matrix of the \(y_j\). These are positive for the admissible independent tuples. This proves the Jacobian assertion, including the case of no angular factors in an orthant.

Because \(\operatorname{tr}(k A_z y_j)=\langle z,y_j\rangle\), its derivative in \(t\) is \(\langle J,y_j\rangle=0\). The determinant multipliers in (4) and the Jacobian therefore leave exactly the \(t\)-factor \(L(z)^d/A(z)\); the stated facet weights are unchanged. For an independent new row \(x\) use \(W(t)=\Pr(\langle u,x\rangle<0)\). As there is at least one other point, a \(d\)-tuple forms a facet exactly when precisely one of the two orientations places all remaining points on its positive side. Thus each fixed chart section contributes, up to a nonnegative \(t\)- and \(n\)-independent factor,
\[
             I_n=\binom nd\int_a^b \frac{L(z)^d}{A(z)}
                                  (1-W(t))^{n-d}\,dt .               \tag{8}
\]

## 3. The scalar comparison and strictness

By (5) after changing a fresh row by \(k A_z\), \(W\) is the probability of \(D_0(y):=-\sum_i\ell_i y_i>0\) for independent gammas of shape \(\gamma_i\) and rates \(z_i\). Write
\[
 F=\frac{W}{L}=\int_{y>0,\,D_0(y)>0} \prod_i\frac{y_i^{\gamma_i-1}}{\Gamma(\gamma_i)}
                                       e^{-\sum_i z_i y_i}\,dy.
\]
Local differentiation yields \(F'/F=\mathbb E[D_0\mid D_0>0]\). For the coordinate with \(c_i=b\), condition on all other coordinates: a nonnegative threshold \(u\) makes the positive excess an increasing tilt of the rate-\(z_i\) exponential by \((s+u)^{\gamma_i-1}\), and a negative threshold gives a mean at least \(\gamma_i/z_i\). Thus \(F'/F\ge1/(b-t)\), using \(\gamma_i\ge1\).

The gamma divergence calculation is entirely in this scalar orthant, not at the boundary of the Jordan cone. For \(B=\{i:c_i>t\}\) and \(N=\{i:c_i<t\}\), let
\[
 C_i=\int_{\{y>0,\,\sum\ell_j y_j=0\}} y_i
           \prod_j\frac{y_j^{\gamma_j-1}}{\Gamma(\gamma_j)}
           e^{-\sum_j z_jy_j}\frac{d\mathcal H^{r-1}(y)}{\sqrt r},
 \qquad C=\sum_{i\in B}C_i=\sum_{j\in N}C_j.
\]
The constants are finite, strictly positive and independent of \(t\). With \(q(y)=\prod_i y_i^{\gamma_i-1}/\Gamma(\gamma_i)\), differentiation of \(Lq(y)e^{-\sum z_i y_i}\) is \(L\sum_i(\ell_i/z_i)\partial_{y_i}(y_i q(y)e^{-\sum z_i y_i})\). Integrating on \(D_0>0\) gives the flux with outward normal \(\ell/\sqrt r\); coordinate flux vanishes by \(y_i^{\gamma_i}\), and infinity by exponential decay, using truncation first. Consequently
\[
 W'=L\sum_i C_i/z_i=(L/P_0)R,\qquad
 R=\sum_{i\in B,j\in N}\frac{C_iC_j}{C}(c_i-c_j)\prod_{h\ne i,j}z_h.   \tag{9}
\]
The probability \(W\) increases from zero to one, by its derivative and the one diverging coefficient in the original normal at each endpoint.

Changing \(t\) to \(w=W(t)\) in (8) gives \(1/d\) times the expectation under the \(d\)-th uniform order statistic of
\[
         H(W(t))=\frac{F^{-(d-1)}}{(A(z)/P_0)R}.
\]
Each factor of \(A(z)/P_0\) has weight \(g_i-1\ge0\), each term of \(R\) omits one \(B\)-index, and negative logarithmic contributions arise only from \(B\). Therefore
\[
        (\log((A(z)/P_0)R))'\ \ge\
                -\frac{\sum_{i\in B}g_i-1}{b-t}.                     \tag{10}
\]
Since \(\sum_{i\in N}g_i\ge1\), the numerator cost \(\sum_{i\in B}g_i-1\) is at most \(D-2=d-1\). If \(\sum_{i\in N}g_i>1\) this already gives \((\log H(W(t)))'<0\). Otherwise \(N\) consists of one index of a rank-one factor (\(g_i=1\) only for such a simple factor). Then \(|B|\ge2\): if \(|B|=1\) the other simple factor would necessarily also have rank one, violating \(D\ge3\). In the terms of (9) omitting \(i\) at knot \(b\), all retained \(B\)-factors of \(R\) have larger \(z_h>b-t\), with at least one retained. This makes (10) strict after taking a positive weighted average, including the pure orthant. Hence \(H\) is always strictly decreasing.

For completeness the integrals at fixed other chart variables are finite: \(d\gamma_i-g_i\ge0\) since \(\gamma_i\ge1\) and \(d=D-1\ge g_i\) (for non-rays \(D\ge2g_i\), and for rays \(g_i=1\)). The probability factor is bounded by one on a knot interval of length at most one. Coupling the uniform order statistic with one extra point strictly lowers it with positive probability. Thus \(I_{n+1}>I_n\) pointwise in the other chart variables. Integration with the nonnegative factors proves the weighted assertion and its strictness criterion. Full-dimensional affine general position holds almost surely since (1) has a positive density on the relative interior. Realization by realization each facet of a simplicial \(d\)-polytope has \(d\) ridges and each ridge belongs to exactly two facets, proving the ridge claim.

Finally, for a section \(\{\langle a,x\rangle=1\}\) giving another bounded base, \(a\in\Omega\) under self-duality. The cone automorphism \(P(a^{-1/2})\) satisfies \(\langle a,P(a^{-1/2})x\rangle=\operatorname{tr}x\) and maps the original base affinely onto this base. Uniform laws are preserved by this affine change of variables. On each simple factor determinant powers are multiplied by a constant, so (1) transfers as well.
