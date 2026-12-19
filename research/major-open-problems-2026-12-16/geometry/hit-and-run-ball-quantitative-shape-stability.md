# Quantitative ball stability for the uniform slice-resampling spectral gap

Let \(K\subset\mathbb R^d\), \(d\ge2\), be a convex body with its uniform probability law. From \(x\), choose a Haar \(q\)-subspace \(U\), \(1\le q<d\), and resample uniformly in \(K\cap(x+U)\). Write \(\lambda=\lambda(K,q)\) for its \(L^2\) spectral gap and \(\varepsilon=q/d-\lambda\) for the nonnegative deficit. Let \(B\) be the Euclidean ball with the centroid and volume of \(K\), \(A=|K\triangle B|/|K|\), and \(h=d_H(K,B)/\operatorname{rad}(B)\).

**Theorem.** For sufficiently small \(\varepsilon\), with constants and the threshold depending only on \(d\),
\[
A\le C_d\varepsilon^{1/(q+3)},\qquad h\le C_d\varepsilon^{2/((q+3)(d+1))}.
\]
For ordinary chord resampling (\(q=1\)) these improve to \(A\le C_d\sqrt\varepsilon\) and \(h\le C_d\varepsilon^{1/(d+1)}\). After centering and Euclidean scaling to \(\mathbb E|X|^2=1\), every covariance eigenvalue is \(1/d+O_d(\varepsilon)\).

This is a stability companion to the [exact ball extremizer](hit-and-run-ball-exact-maximal-slice-resampling-gap.md), not a claim about a mixing algorithm, worst-case lower gap, or optimal stability exponents. [Böröczky's quantitative section symmetry](https://arxiv.org/abs/0901.3340) concerns affine isoperimetric deficits and is different; [Kook–Vempala](https://arxiv.org/abs/2608.16878) study the arbitrary-body hit-and-run lower-bound problem. The proof combines subspace Plancherel with a bootstrapped thin-chord estimate.

## 1. Uniform geometry from coordinate tests

Translate and scale so \(X\) is centered with \(\mathbb E|X|^2=1\); write \(\Sigma=\operatorname{Cov}X\), \(m_U(y)=\mathbb E[\pi_U X\mid \pi_{U^\perp}X=y]\). The conditional expectation projections are the fixed-\(U\) operators, so the Dirichlet form is \(\mathcal E(f)=\mathbb E_U\,\mathbb E[\operatorname{Var}(f\mid\pi_{U^\perp}X)]\). In particular
\[
 D:=\mathbb E_U\mathbb E|m_U|^2
   =q/d-\sum_{i=1}^d\mathcal E(X_i)\le\varepsilon                         \tag{1}
\]
by conditional variance and the variational lower bound \(\mathcal E(X_i)\ge\lambda\,\operatorname{Var}X_i\).

Take a maximum-eigenvalue vector \(v\) of unit norm, with eigenvalue \(L\). The \(v\cdot X\) test, omitting the conditional centroid correction, gives \(\lambda L\le\mathbb E_U v^t\pi_U\Sigma\pi_Uv\). In an eigenbasis starting with \(v\), put \(\alpha=\mathbb E(\pi_U)_{11}^2=q(q+2)/(d(d+2))\), since the squared projection length has the beta law \(\operatorname{Beta}(q/2,(d-q)/2)\) (split the squares of a standard Gaussian direction). The other \(\mathbb E(\pi_U)_{i1}^2\) all equal \(b=(q/d-\alpha)/(d-1)>0\) by idempotence. Thus \(\lambda\le\alpha-b+b/L\), or \(\varepsilon\ge b(d-1/L)\). Trace one now gives the claimed covariance conclusion, since \(b\) has a positive minimum over \(1\le q<d\).

For every \(x\in K\), integrate \(|z|^2\) on \((x+K)/2\subset K\) to obtain \(1\ge 2^{-d}(|x|^2+1)/4\). Thus \(K\subset C_dB_1\). If \(Y=u\cdot X\), then \(\mathbb E Y_+=\mathbb E Y_-\ge\mathbb E Y^2/(2C_d)\). For small deficit the covariance estimate gives \(\mathbb E Y^2\ge 1/(2d)\) uniformly, so all support distances from zero are bounded below. Hence \(c_d B_1\subset K\subset C_dB_1\), and the same bounds hold for its volume-matched ball.

## 2. All slices: angular Fourier deficit

Set \(f=1_K/|K|\), let \(\bar f\) be its rotation average, and write \(\varphi,\bar\varphi\) for their Fourier transforms with phase \(e^{i\xi\cdot x}\). The transverse projection density is \(a_U(y)=|K\cap(y+U)|_q/|K|\le C_d\). For \(\xi\in U^\perp\), \(\pi_U\nabla\varphi(\xi)\) is \(i\) times the subspace Fourier transform of \(a_U m_U\), by Fubini. Plancherel on \(U^\perp\) and (1) imply
\[
 \mathbb E_U\int_{U^\perp}|\pi_U\nabla\varphi(\xi)|^2\,d\xi
 \le C_d\,\mathbb E_U\int_{U^\perp}a_U(y)|m_U(y)|^2\,dy\le C_d\varepsilon .
\]
In polar coordinates in \(U^\perp\), the spherical measure is the product of its fixed surface area and normalized angular law; this also works for its one-dimensional case (\(S^0\)). The joint law of \((U,\theta)\) with \(\theta\) uniform in the unit sphere of \(U^\perp\) is rotation invariant, and therefore disintegrates as uniform \(\theta\in S^{d-1}\), followed by Haar \(U\subset\theta^\perp\). Averaging \(\pi_U\) on \(\theta^\perp\) gives \(qI/(d-1)\) there. The spherical Poincaré inequality (first eigenvalue \(d-1\), applied to real and imaginary parts), with spherical derivative \(r\) times the tangential Euclidean derivative, yields
\[
 \int_0^\infty r^{d-q-3}\int_{S^{d-1}}
      |\varphi(r\theta)-\bar\varphi(r\theta)|^2\,d\sigma(\theta)\,dr
     \le C_d\varepsilon,                                                    \tag{2}
\]
where \(\sigma\) is probability measure. The full \(d\)-dimensional Fourier energy inside radius \(T\) is therefore at most \(C_d\varepsilon T^{q+2}\).

At high frequency, slicing \(K\) along the translation direction gives \(\|f(\cdot+y)-f\|_2^2\le C_d |y|\): each fiber is an interval with symmetric difference at most \(2|y|\), and the projected area and normalization are bounded as in §1. Average this inequality over a Gaussian \(y\) with covariance \(T^{-2}I\) and use Plancherel. The multiplier \(2(1-e^{-|\xi|^2/(2T^2)})\) is bounded below for \(|\xi|>T\); hence \(\int_{|\xi|>T}|\varphi|^2\le C_d/T\). Rotation averaging is the orthogonal projection onto radial functions and commutes with the cutoff, so the same bound holds for \(\varphi-\bar\varphi\). Optimizing at \(T=\varepsilon^{-1/(q+3)}\) gives \(\|1_K-\overline{1_K}\|_{L^2(dx)}^2\le C_d\varepsilon^{1/(q+3)}\). When \(\varepsilon=0\), let \(T\to\infty\).

## 3. Converting radialization to shape

The rotation average of \(1_K\) at radius \(r\) is the fraction \(p(r)\) of the sphere lying in \(K\). It decreases in \(r\), since \(0\in K\). Radial integration gives the squared radialization error by integrating \(p(1-p)\) against the full radial volume element. Replacing \(p\) by its threshold at \(1/2\) gives a centered ball with symmetric-difference volume at most twice that error, since \(\min(p,1-p)\le2p(1-p)\). Concentric adjustment to volume \(|K|\) at most doubles the difference. Thus \(A\le C_d\|1_K-\overline{1_K}\|_2^2\) in the normalization of §1.

First \(h\lesssim_d A^{1/d}\): if one body has a point \(x\) protruding distance \(s=d_H(K,B)\) from the other, pass a supporting plane to the latter perpendicular to the nearest-point segment. Interpolate \(x\) with the common inner ball at weight \(\tau=s/(2(C_d+c_d))\) toward that ball, decreasing \(c_d\) or increasing \(C_d\) if needed to have \(\tau<1\). The resulting ball of radius \(\tau c_d\) lies in the protruding body and beyond the support plane; here \(C_d\) also bounds \(|x|\). This proves the claimed first estimate since both body volumes and the comparison radius are bounded above and below.

For small \(h\) rescale the comparison ball to radius 1. Hausdorff distance of convex bodies is the supremum of support-function differences, so \((1-h)B_1\subset K\subset(1+h)B_1\). If \(h\) is an inward support deficit, \(K\) misses a unit-ball cap of depth \(h\). If it is outward, a furthest point is \(x=(1+h)u\in K\) for some unit \(u\). The set \(\{(3x+y)/4:y\in (1-h)B_1,\ u\cdot y\ge1-2h\}\) lies in \(K\setminus B_1\), by convexity and its height \(u\cdot(3x+y)/4\ge1+h/4\). It has a fixed fraction of a cap volume of depth \(h\) in a ball of radius \(1-h\). Both cap volumes are \(\gtrsim_d h^{(d+1)/2}\) by slicing perpendicular to the axis. This establishes \(h\lesssim_d A^{2/(d+1)}\), proving the Hausdorff assertion for all \(q\).

## 4. Chords: reflection and the bootstrapped thin rim

Keep the comparison radius 1; the normalized second moment is still bounded, so the right-hand side of (1) is now at most \(C_d\varepsilon\). For each line direction \(u\), put \(V=\pi_{u^\perp}K\) and let \(\ell(y)\) and \(m(y)\) be the chord length and the signed midpoint along \(u\). Reflection \(R_u\) in \(u^\perp\) makes the fiber symmetric difference of length \(2\min(\ell,2|m|)\). The mean over \(u\) of \(\int_V\ell m^2\) is at most \(C_d\varepsilon\) by (1).

Concavity of \(\ell\) (by inclusion of interval combinations) and \(\ell(0)\ge c_d\) give \(|\{y\in V:\ell(y)<t\}|\le C_dt\) for small \(t\), since the \((1-t/c_d)\)-dilate of \(V\) has length at least \(t\). Hence fibers shorter than \(t\) cost \(O_d(t^2)\). We claim the reciprocal integral over longer fibers obeys
\[
 \int_{\{\ell\ge t\}}\frac{dy}{\ell(y)}
        \le C_d\bigl(1+\sqrt h\,\log(e/t)\bigr),                             \tag{3}
\]
uniformly in \(u\), for \(0<h<1/4\). In \(|y|\le1-2h\), a chord of the contained \((1-h)B_1\) bounds \(\ell\) below; the integral of the reciprocal of this ball chord on its entire projection is bounded uniformly (the edge singularity is an inverse square root). For the rest, the projected outer shell has volume \(O_d(h)\). At its inner radius \(1-2h\) the ball chord is at least \(c_d\sqrt h\). On each ray, between this radius and its boundary radius \(r_V\le1+h\), concavity gives length at least \(c'_d(r_V-|y|)/\sqrt h\). Thus the outer shell's length-\(<s\) subset has volume at most \(C_d\sqrt h\,s\) for \(s\le c_d\sqrt h\). The part of the shell with \(\ell\ge c_d\sqrt h\) costs \(O_d(\sqrt h)\) in (3); integrating the sublevel bound against \(s^{-2}\) for \(t\le s\le c_d\sqrt h\) proves the rest, with an empty small-length range if \(t>c_d\sqrt h\).

By Cauchy–Schwarz, for each \(u\) the reflection difference is at most \(C_d t^2+4(\int_V\ell m^2)^{1/2}(\int_{\ell\ge t}1/\ell)^{1/2}\). Take \(t=\varepsilon^{1/4}\). Already §§2–3 imply \(h=O_d(\varepsilon^{c_d})\) for some \(c_d>0\), so (3) is bounded by a constant and averaging gives \(\mathbb E_u|K\triangle R_uK|\le C_d\sqrt\varepsilon\). The cases \(h=0\) or \(\varepsilon=0\) need no cutoff.

For clarity, the rotation-trace step converting this reflection average into radialization is dimension-normalized as follows. On each sphere \(Q_u=(I+R_u)/2\) acting on functions is the projection onto reflection-invariants. The mean projection acts on degree-\(\ell\) spherical harmonics by the invariant dimension fraction, since the mean commutes with the orthogonal group. The reflection-invariant homogeneous polynomials are polynomials in the \(d-1\) fixed coordinates and the square of the remaining one; subtracting the multiples of \(|x|^2\) gives the invariant harmonic dimension \(\binom{\ell+d-2}{d-2}\). The full dimension is this plus \(\binom{\ell+d-3}{d-2}\). At \(\ell\ge1\) the ratio is \((\ell+d-2)/(2\ell+d-2)\le(d-1)/d\), including \(d=2\). Thus for \(F=1_K\), integrating the harmonic bound over radii gives
\[
 \|F-\bar F\|_2^2\le d\,\mathbb E_u\|F-Q_uF\|_2^2
           = (d/4)\,\mathbb E_u |K\triangle R_uK|.
\]
Together with §3 this proves the log-free chord bounds.
