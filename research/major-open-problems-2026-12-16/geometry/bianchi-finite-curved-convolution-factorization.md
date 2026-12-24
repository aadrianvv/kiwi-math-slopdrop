# Finite convolutions uniquely determine curved factors in dimensions two and three

A convex body is compact and has nonempty interior. In dimension \(d=2\), let \(\mathcal K\) be the class of convex bodies with \(C^2\) boundaries and positive curvature everywhere. In dimension \(d=3\), let \(\mathcal K\) be the class of \(C^2\) convex bodies with positive Gaussian curvature whose tangent graph Hessians have a uniform Dini modulus; \(C^{2,\alpha}_+\) for every \(\alpha>0\) suffices. For \(K\in\mathcal K\), write \(\nu_K\) for the uniform probability measure on \(K\).

**Theorem.** In either class, if \(K_1,\ldots,K_p,L_1,\ldots,L_q\) all belong to \(\mathcal K\) and
\[
  \nu_{K_1}*\cdots *\nu_{K_p}=\nu_{L_1}*\cdots *\nu_{L_q},
\]
then \(p=q\), and there are a permutation \(\pi\) and vectors \(v_i\) with \(\sum_i v_i=0\) such that \(K_i=L_{\pi(i)}+v_i\) for every \(i\). Conversely, these conditions imply the convolution equality. The same theorem holds with unnormalized indicators in place of uniform probability measures.

**Scope and priority.** This is an arbitrary-arity strengthening, allowing the number of summands itself to be unknown, of the [planar four-body \(C^2_+\) cross-covariogram theorem](bianchi-planar-cross-covariogram-c2.md) answering [Bianchi's 2005 Problem 3](https://people.dimai.unifi.it/bianchi/lavori/bianchi_open_prob_covar_Matematiche.pdf#page=6) (publication 2006), and its [dimension-three Dini companion](bianchi-three-dimensional-cross-covariogram-dini.md). The two-factor scope is already established in those manuscripts, not a second closure. Bianchi's [2016 Theorems 4.2 and 6.3](https://arxiv.org/pdf/1312.7816#page=17) develop the Kobayashi analytic-zero-branch method and give the four-body planar result for \(C^8_+\). [Chen's 2026 preprint, Theorems 1.1 and 1.3](https://hexagonmath.org/pdf/2611.00679v2#page=3) treats the ordinary autocovariogram and the full zero set of one body. Its Theorem 1.4 gives ordered width-curvature rigidity in dimension three, used below. None of these statements supplies the arbitrary-arity matching step. No claim is made for bare \(C^2_+\) in dimension three, for higher dimensions, or for less regular competitors.

## 1. The radial zeros we will use

Let \(F_X(\zeta)=\int_X e^{i\zeta\cdot x}\,dx\), with complex bilinear dot product. For real \(u\in S^{d-1}\), set \(a_X(u)=-h_X(-u)\), \(b_X(u)=h_X(u)\), and \(w_X(u)=b_X(u)-a_X(u)>0\). Write \(\kappa_\pm(u)\) for the (Gaussian) curvatures at the support points with normal \(\pm u\), and set \(c_\pm(u)=\kappa_\pm(u)^{-1/2}\).

For a finite family of bodies there is a fixed \(M\) sufficiently large such that, for each body, every sufficiently rightward zero of \(z\mapsto F_X(zu)\) in \(|\Im z|\le M\) belongs to one of the simple branches
\[
 z_{m,X}(u)=\frac{2\pi(m+\eta)}{w_X(u)}+
       i\,\frac{\log(c_+(u)/c_-(u))}{w_X(u)}+o(1),
 \qquad m\to\infty,\qquad
 \eta=\frac{d-1}{4}.                                                  \tag{1}
\]
Conversely each branch is inside that strip. The error is uniform in \(u\), and the branch functions are globally real analytic on \(S^{d-1}\). The integer label is the same at every direction; no statement about zeros outside the fixed strip is needed.

Here are the bounded-strip estimates that yield (1). In the plane the divergence theorem expresses \(iz F_X(zu)\) as the boundary oscillatory integral with weight \(u\cdot n\). In arclength \(s\), the real phase \(\phi_u(s)=u\cdot x(s)\) has just two critical points with second derivatives \(-\kappa_+(u)\) and \(+\kappa_-(u)\). Choose fixed-radius cutoff arcs about the critical locations, small enough to keep the second derivative uniformly bounded away from zero there; the inverse Gauss map and compactness give uniform separations. For \(z=t+iy\), \(|y|\le M\), absorb \(e^{-y\phi_u}\) in the \(C^1\) amplitude. In each critical arc, rescale \(s-s_0\) by \(t^{-1/2}\). On \(|s-s_0|\le R t^{-1/2}\) Taylor's theorem with a uniform second-derivative modulus yields the truncated quadratic-phase integral, with \(o(t^{-1/2})\) error at fixed \(R\). On the remainder of that arc, integrate once by parts using \(|\phi_u'|\ge c|s-s_0|\); the boundary terms and the integral of the differentiated amplitude divided by the phase derivative are bounded by \(Ct^{-1/2}/R\). On the noncritical arcs the bound is \(O(t^{-1})\). Let \(R\to\infty\) in the Fresnel integrals. This gives
\[
 iz\sqrt{t/(2\pi)}\,F_X(zu)
 =c_+(u)e^{izb_X(u)-i\pi/4}
   -c_-(u)e^{iza_X(u)+i\pi/4}+o(1).
\]
Replacing \(\sqrt t\) by the holomorphic branch \(\sqrt z\) on the right half-plane leaves the same uniform asymptotic because \(\sqrt z/\sqrt t=1+O_M(1/t)\).

In dimension three use the [Dini cap estimate, §1](bianchi-three-dimensional-cross-covariogram-dini.md#1-dini-cap-asymptotic), namely
\[
 \frac{z^2}{2\pi}F_X(zu)
 =-c_+(u)e^{izb_X(u)}-c_-(u)e^{iza_X(u)}+o(1).
\]
For clarity, the Dini input here controls the second derivative of the parallel section area near each support plane by \(C\omega(C\sqrt{s})/s\), with \(s\) the inward height; two integrations by parts then apply the uniform Riemann–Lebesgue lemma to an \(L^1\)-compact family. This recovers the endpoint slopes \(2\pi c_\pm\). 

After division by a nonzero exponential and a nonzero constant, both holomorphically normalized formulas have leading model \(e^{iw_X(u)z}-e^{2\pi i\eta}c_-(u)/c_+(u)\). Its roots are exactly the centers in (1). Widths are uniformly bounded above and below, the positive \(c_\pm\) are continuous, and \(M\) can be taken larger than all the center heights by at least 1. Fix any sufficiently small disk radius (less than half the minimal spacing and \(1/2\)). The model modulus is uniformly bounded below on the disk boundaries and, by reduction modulo the real period, in the strip outside the disks. Rouché therefore gives a unique zero counted with multiplicity in each sufficiently rightward disk and no other zero there in the strip. Taking arbitrarily small fixed radii proves the \(o(1)\). A simple radial zero has nonzero \(z\)-derivative; apply the analytic implicit function theorem to \(F_X(zu)\) in a real-analytic sphere chart (locally complexified). Continuity of the centers and uniqueness inside their disjoint disks identify the local solutions with the same label \(m\) throughout. The uniform error puts each root strictly inside its disk, so the charts give globally defined real-analytic \(z_{m,X}\).

## 2. Selecting one factor out of an arbitrary finite product

Allow the Fourier identity, at each step, to have a nonvanishing factor \(C e^{i\zeta\cdot v}\) between its two sides, where \(C\ne0\) and \(v\in\mathbb R^d\). Initially \(v=0\); passing from uniform probability densities to the \(F_X\) only introduces the volumes into \(C\). Compact support and Fubini give this identity on the whole complex domain.

For a factor \(X\) on one side and every sufficiently large \(m\), its exact zero branch \(z_{m,X}(u)\) must be a zero of a factor on the other side, for every \(u\). By (1), at each such \(u\) it belongs to a branch \(z_{j,Y}(u)\) of a factor \(Y\) on the other side. There are countably many possible pairs \((j,Y)\). For fixed \((j,Y)\), equality of the two analytic functions defines a closed set on the sphere and has empty interior unless it holds on the whole connected sphere. Baire's theorem thus gives a single \((j,Y)\) for which equality holds **globally in \(u\)**. In particular if one product is empty and the other nonempty the nonvanishing exponential identity is impossible, by (1).

Suppose both sides are nonempty. Fix one direction \(u_0\), and let \(X\) be a factor of largest width \(W=w_X(u_0)\) among both sides; interchange sides if needed. For each candidate \(Y\) on the other side with \(w_Y(u_0)<W\), put \(s_Y=w_Y(u_0)/W\). Choose infinitely many \(m\to\infty\) such that the distance of \(m s_Y\) to \(\mathbb Z\) tends to zero simultaneously for all these finitely many \(Y\). The elementary pigeonhole approximation on the finite torus gives such \(m\): its approximate return times are unbounded, or one bounded return time is exact and its multiples work. With no strict ratios, take all \(m\).

If \(z_{m,X}(u_0)=z_{j,Y}(u_0)\), (1) shows \(j\to\infty\) as \(m\to\infty\), and the real parts give
\[
    s_Y(m+\eta)-(j+\eta)=o(1).
\]
For \(s_Y<1\) this is impossible along the chosen sequence: modulo one its left side tends to \((s_Y-1)\eta\), strictly between \(-1\) and zero and not an integer. The conclusion holds eventually for all the finitely many strict ratios. Thus a globally matched \(Y\) for every sufficiently large chosen \(m\) has width \(W\) at \(u_0\), and \(j=m\) by the same real-part comparison. Passing to an infinite subsequence uses a fixed factor \(Y\). Equality of the branches for these indices at *every* \(u\) now implies, by comparing their leading real parts and their limiting imaginary parts,
\[
   w_X=w_Y,\qquad
   \frac{\kappa_X(-u)}{\kappa_X(u)}
      =\frac{\kappa_Y(-u)}{\kappa_Y(u)}
      \quad (u\in S^{d-1}).                                           \tag{2}
\]
In particular no assumption about separation of width functions over the sphere, rational independence of their widths, or genericity of the factors is needed.

## 3. Reconstruction and cancellation

For planar bodies, the curvature radius in angle coordinates is \(r=h''+h=1/\kappa\). Since \(w(\theta)=h(\theta)+h(\theta+\pi)\), (2) gives both the sum \(r(u)+r(-u)=w''+w\) and the ordered ratio \(r(u)/r(-u)\), hence the whole radius function. The support functions then differ by a solution of \(f''+f=0\), a translation.

For the three-dimensional class, apply [Chen, Theorem 1.4](https://hexagonmath.org/pdf/2611.00679v2#page=3), or the short proof in [the Dini companion, §2](bianchi-three-dimensional-cross-covariogram-dini.md#2-cross-factor-matching-and-reconstruction). Its hypotheses hold by the \(C^2\) inverse Gauss parametrization and uniformly positive radius matrices. An odd difference of support functions satisfies an elliptic equation with coefficient the integral of the sum of the two inverse antipodal radius matrices along the interpolation, by differentiating the equality of log determinant ratios. Its degree-one extension to \(\mathbb R^3\) is locally \(W^{2,2}\), including the origin, because its Hessian is \(O(1/|x|)\). The [Han–Nadirashvili–Yuan linearity theorem](https://arxiv.org/pdf/math/0201241#page=2) gives that this difference is linear.

Thus one matched pair differs by a translation \(v_i\), and the corresponding transforms differ by \(e^{i\zeta\cdot v_i}\). Cancel the matched entire factors on an open set where they are nonzero and then use the identity theorem, retaining the nonvanishing factor in the new identity. Repeat. Neither side can run out ahead of the other, by the zero lemma. After all factors cancel, the original equality of uniform probability transforms reads \(e^{i\zeta\cdot\sum_i v_i}=1\); for indicators the scalar is likewise one since matched bodies have equal volumes. This gives \(\sum_i v_i=0\). Translation covariance and commutativity of convolution prove the converse.
