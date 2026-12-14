# Sharp asymptotics for intersection bodies and the seventh Busemann–Petty minimum

Research draft. Proposed proof, pending independent review.

## 1. Statements

All bodies below are full-dimensional, convex and origin-symmetric. Use \(\kappa_j=|B_2^j|\), \(\sigma\) uniform probability on \(S^{n-1}\), \(dS_K\) the ordinary surface area measure, and
\[
 \begin{split}
 &V=|K|,\qquad A_K(u)=|K\cap u^\perp|_{n-1},\qquad
 \rho_{IK}(u)=A_K(u),\\
 &L_K=V^{-1/n}(\det{\rm Cov}(Y))^{1/(2n)}
       \qquad (Y\text{ uniform on }K).
 \end{split}
\]
The last quantity is the isotropic constant. **Isotropic** here means \({\rm Cov}(Y)=I_n\), so \(L_K=V^{-1/n}\) in this position. Write
\[
 w(D)=\int h_D\,d\sigma,\qquad
 {\rm vr}(D)=(|D|/\kappa_n)^{1/n}
\]
for mean support (half mean width) and volume radius. The polar is denoted by \(D^\circ\).

**Theorem 1.** For isotropic \(K\), put \(D=IK/V\). Uniformly over all such bodies as \(n\to\infty\),
\[
 \boxed{\quad w(D),\ {\rm vr}(D),\ \frac1{{\rm vr}(D^\circ)}
                      \ \longrightarrow\ \frac1{\sqrt{2\pi}}.\quad}
 \tag{1}
\]
In particular \((|IK|\,|(IK)^\circ|/\kappa_n^2)^{1/n}\to1\) uniformly, without an isotropic-position assumption in the product. This is an \(n\)-th root assertion, not a volume-product ratio tending to 1.

Here are consequences for [Busemann–Petty (1956), Problems 7 and 2](https://doi.org/10.7146/math.scand.a-10457).

**Theorem 2.** With no position restriction,
\[
 \begin{split}
  \beta(K)&:=\kappa_{n-1}\int_{S^{n-1}}\frac{dS_K(u)}{A_K(u)}
       \ \ge\ (1-o(1))\,n\kappa_n\,\sqrt{2\pi e}\,L_K,\\
  \inf_{K=-K}\beta(K)&\ \sim\ n\kappa_n .
 \end{split}
 \tag{2}
\]
This gives the sharp leading asymptotic for the **Busemann** area of the unit sphere (Problem 7, multiplied by \(\kappa_{n-1}\)). It neither identifies the exact minimizers nor asserts that the ball minimizes in each dimension. The finite-dimensional behavior can differ: see the [dimension-three counterexample and higher-dimensional local theorem](THREE.md). The factor depending on \(L_K\) is useful: any asymptotically minimizing sequence must satisfy \(L_K\to1/\sqrt{2\pi e}\).

For the normalized Problem 2 functional, uniformly in \(K\),
\[
 {\cal B}(K):=V^{1-n}\int A_K(u)^n\,d\sigma(u),
 \qquad
 \boxed{\quad {\cal B}(K)^{1/n}
            =\frac{1+o(1)}{\sqrt{2\pi}\,L_K} .\quad}
 \tag{3}
\]
Thus determining the exponential base in this minimum reduces to determining the sharp symmetric isotropic constant. No candidate value for the latter is assumed. Equation (3) does not give a \(1+o(1)\) estimate for the full functional.

### Background and point of the proof

For isotropic \(K\), \(\rho_D(u)\) is the density at zero of the variance-one projection \(\langle u,Y\rangle\). Classical Hensley–Borell bounds compare these radii to universal constants (see [Koldobsky–Paouris–Zymonopoulou, §1](https://arxiv.org/pdf/1105.2629#page=3)). The [central limit theorem for convex bodies](https://arxiv.org/pdf/math/0611577#page=1) controls typical projections. But typical radii alone do not directly control the \(n\)-th power mean. The key below is a Gaussian approximation that allows an adversary to choose **any** orthogonal coordinate after the random direction is chosen. This controls the **support** in typical directions and hence both volume radii. We use only the 2023 logarithmic Poincaré bound, not a dimension-free conjecture.

The isoperimetrix argument relating \(\beta\) to the polar intersection body is classical; compare [Mustafaev (2006), §§4–5](https://emis.de/ft/14341). The input to that argument here is (1).

## 2. A uniform Gaussian coordinate

Let \(Y=Y_n\) be any isotropic log-concave random vector (centered with identity covariance). Symmetry is not required in §§2–3. For a fixed \(r\ge1\), the following holds for \(\theta\) uniform on \(S^{n-1}\), evaluating the laws of projections of \(Y\) at fixed directions:
\[
 \sup_{\substack{v_1,\ldots,v_r\in\theta^\perp\\
                  \langle v_i,v_j\rangle=\delta_{ij}}}
 d_{\rm BL}\!\left(
 {\cal L}(\langle\theta,Y\rangle,Z),\
 \gamma_1\otimes{\cal L}(Z)\right)
 \ \xrightarrow{\ \mathbb P_\theta\ }\ 0,\qquad
 Z=(\langle v_i,Y\rangle)_{i=1}^r .
 \tag{4}
\]
Here \(\gamma_1=N(0,1)\) and \(d_{\rm BL}\) is bounded-Lipschitz distance, metrizing weak convergence. The orthogonal coordinates in (4) need neither be Gaussian nor be independent of one another.

Indeed fix \(k\ge1\). For vectors in the Euclidean unit ball define the multilinear map
\[
 T_k(v_1,\ldots,v_k)=
  \mathbb E\left[Y\prod_{i=1}^k\langle Y,v_i\rangle\right]
  -\sum_{i=1}^k v_i\,\mathbb E\prod_{a\ne i}\langle Y,v_a\rangle .
 \tag{5}
\]
Let \({\cal T}_k\) be its image on that product of balls. We use the following estimates, uniform over nonfree arguments in the unit ball:

* \(\sup_{t\in{\cal T}_k}|t|\le C_k\).
* With one argument free the matrix has squared Hilbert–Schmidt norm at most \(C_k\log(en)\).
* With \(j\ge2\) arguments free the tensor, including its output index, has squared Hilbert–Schmidt norm at most \(C_k n^{(j+1)/2}\).

Constants subscripted by \(k\) may depend on this fixed degree, but not on the dimension or the law. We give details. All one-dimensional marginals in unit directions have uniform exponential tails by log-concavity and variance one. For instance, the survival function is log-concave, is at least \(3/4\) at \(-2\) and at most \(1/4\) at \(2\), and one applies this also to the opposite direction. Thus Hölder and testing the output against unit vectors give the first bound. We use
\[
 {\rm Var}\,q(Y)\le C\log(en)\,\mathbb E|\nabla q(Y)|^2
 \tag{6}
\]
from [Klartag (2023), Theorem 1.2 and (1.4)](https://arxiv.org/pdf/2303.14938#page=3). For polynomials one can truncate smoothly, using finiteness of moments. With the first argument free, write \(F=\prod_{i=2}^k\langle Y,v_i\rangle\). The first term in (5) and the correction for the first argument combine to \(\mathbb E[(YY^t-I)F]\). Against any matrix of Hilbert–Schmidt norm one, its pairing is a covariance bounded by \(C_k\sqrt{\log(en)}\), by (6) for the associated quadratic form (the gradient has squared expectation at most 4) and \(\mathbb EF^2\le C_k\). The other terms have rank at most one each and bounded norm, proving the second estimate.

For the third, any moment tensor \(\mathbb E[Y^{\otimes b}F]\), with \(F\) a product of at most \(k\) fixed linear factors as above and \(0\le b\le k+1\), has squared Hilbert–Schmidt norm at most \(C_k n^{b/2}\). Indeed with an independent copy \(Y'\) the square is \(\mathbb E[\langle Y,Y'\rangle^b F F']\). By conditioning, \(\mathbb E|\langle Y,Y'\rangle|^{2b}\le C_k\mathbb E|Y|^{2b}\le C_k n^b\), and Cauchy–Schwarz suffices. Apply this with \(b=j+1\) to the first term in (5). A correction for a free argument uses \(b=j-1\) with an identity tensor of squared norm \(n\); one for a fixed argument uses \(b=j\) and a vector of norm at most one. This proves the asserted bounds.

## 3. Entropy from independent translations

We claim the estimate
\[
 \log N({\cal T}_k,4n^{-1/16} B_2^n)\le C_k n^{7/8},
 \tag{7}
\]
where \(N\) denotes covering number. Put \(s^2=n^{-7/8}\) and perturb each fixed argument by an independent \(sG_i\), with \(G_i\) standard Gaussian. By multilinearity, independence, and the preceding Hilbert–Schmidt bounds,
\[
 \mathbb E\left|T_k(v_1+sG_1,\ldots,v_k+sG_k)-T_k(v_1,\ldots,v_k)\right|^2
 \le C_k\!\left(s^2\log(en)+\sum_{j=2}^k s^{2j} n^{(j+1)/2}\right)
 =O_k(n^{-1/4}).
 \tag{8}
\]
Different nonempty subsets of perturbed slots are orthogonal in \(L^2\) by centering in a differing slot. For each single subset the squared expectation is the corresponding tensor norm squared times \(s^{2j}\), not a bound involving the full lengths of the Gaussian vectors. The multilinear formula (5) applies also outside the balls.

For \(n\) sufficiently large, under this shifted Gaussian law, the preimage by \(T_k\) of the \(n^{-1/16}\)-ball about the unperturbed output has probability at least \(1/2\). Under the centered product Gaussian of the same variance its probability is at least \(\frac14\exp(-k/s^2)\): the squared likelihood ratio integrates to \(\exp(\sum |v_i|^2/s^2)\) under the centered law, so use Cauchy–Schwarz. Such preimages are disjoint for outputs separated by \(4n^{-1/16}\). Taking a maximal packing proves (7).

Consequently
\[
 \mathbb E_\theta \sup_{t\in{\cal T}_k}|\langle\theta,t\rangle|
          \le C_k n^{-1/16}.
 \tag{9}
\]
Indeed the Gaussian maximum over the net centers in \({\cal T}_k\) has expectation bounded by \(C_k\sqrt{1+\log N}\) with the packing bound just proved; divide by the mean Gaussian length \(\asymp\sqrt n\), using independence of length and direction, and add the net radius.

For completeness, suppose that (4) fails on some sequence with failure probabilities bounded away from zero for a fixed positive tolerance. By (9), Markov's inequality and diagonal extraction we can select failing \(\theta_n\), on a subsequence, for which the left side inside the expectation in (9) goes to zero for every fixed \(k\). Select corresponding failing frames. The joint laws are tight, have uniform exponential moments in a neighborhood of zero, and after extraction converge weakly and in moments to some \((W,Z_*)\). In (5) use \(a\) copies of \(\theta_n\) and any fixed multiplicities of the orthogonal frame. Pair with \(\theta_n\). This yields, with multi-index \(b\),
\[
 \mathbb E[W^{a+1}Z_*^b]=a\,\mathbb E[W^{a-1}Z_*^b]\qquad(a\ge0),
\]
where the right side is 0 at \(a=0\), and the constant-test case follows by centering. These are precisely the moments of \(\gamma_1\otimes{\cal L}(Z_*)\), which determine the law by exponential integrability. This contradicts the failing distances and proves (4). The proof works for every sequence of laws, hence is uniform.

## 4. From an adversarial second coordinate to mean support

Now let \(Y\) be uniform on isotropic \(K=-K\). Write \(p_u\) for the density of \(\langle Y,u\rangle\). These even log-concave densities of variance one have \(c\le p_u(0)\le C\) and are uniformly Lipschitz on a common neighborhood of zero. Here is one justification. If \(M=p_u(0)\) and \(b=\sup\{x\ge0:p_u(x)\ge M/e\}\), then \(M b\asymp1\) and \(M b^3\asymp1\), by integration on \([0,b]\) and the tail bound \(M e^{-x/b}\) beyond \(b\) (zero past a support endpoint is allowed). Thus \(M,b\asymp1\) and concavity of \(\log p_u\) gives the Lipschitz claim on the middle half of the level interval. In particular any weak limit along such projections has a density continuous near zero with value there the limit of the central densities, by uniform convergence on a smaller interval after extraction.

By (4) and this observation, \(p_\theta(0)\to a_0=1/\sqrt{2\pi}\) in probability over \(\theta\). Moreover
\[
    h_D(\theta)=\sup_{u\in S^{n-1}} \langle \theta,u\rangle\,p_u(0)
                   \ \longrightarrow\ a_0
              \quad\text{in probability}.
 \tag{10}
\]
The lower bound uses \(u=\theta\). To verify the upper bound, take any deterministic sequence of directions for which the supremum in (4) for \(r=1\) tends to zero, and take \(u\) maximizing the support or approximating it to \(o(1)\). Write \(u=\alpha\theta+\sqrt{1-\alpha^2}\,v\), \(v\perp\theta\) unit, \(\alpha\ge0\). Along any subsequence we can pass further so \(\alpha\to b\) and \(\langle v,Y\rangle\) converges in law to \(Z\). If \(b=0\) the product in (10) goes to zero by boundedness. Otherwise \(\langle u,Y\rangle\) converges to \(bG+\sqrt{1-b^2}Z\), \(G\) standard normal independent of \(Z\). Its limiting density is at most \(a_0/b\) by convolution, so the limiting product is at most \(a_0\). This proves (10) by the same bad-sequence principle as in (4). Uniform boundedness now gives convergence of the means of both \(h_D\) and \(\rho_D=p_u(0)\).

The intersection body \(D\) is convex by Busemann's theorem. Jensen and Urysohn give
\[
 \int \rho_D\,d\sigma\le {\rm vr}(D)\le w(D).
\]
Also \(1/w(D)\le {\rm vr}(D^\circ)\) by \(\rho_{D^\circ}=1/h_D\) and Jensen, and \({\rm vr}(D^\circ)\le1/{\rm vr}(D)\) by Blaschke–Santaló. This proves (1). The transformation formula \(I(TK)=|\det T|T^{-t} IK\) follows from transforming central sections, giving the stated position-independence.

## 5. The two extremal consequences

Both \(\beta\) and \({\cal B}\) are invariant under invertible linear transformations. For \(\beta\), under \(T\) the area and the section at a corresponding normal both acquire the factor \(|\det T||T^{-t}u|\); for \({\cal B}\), use \({\cal B}=|IK|/(\kappa_n V^{n-1})\). Work in the isotropic position above, so \(V^{-1/n}=L_K\). Then
\[
 {\cal B}(K)^{1/n}=V^{1/n}{\rm vr}(D)
\]
gives (3). For \(\beta\), the support \(h_{D^\circ}(u)=V/A_K(u)\) gives by Minkowski's first inequality
\[
 \beta(K)=\frac{\kappa_{n-1}}{V}\int h_{D^\circ}\,dS_K
      \ \ge\ n\kappa_{n-1}V^{-1/n}\kappa_n^{1/n}{\rm vr}(D^\circ).
\]
Use \(\kappa_{n-1}/\kappa_n\sim\sqrt{n/(2\pi)}\) and \(\kappa_n^{1/n}\sim\sqrt{2\pi e/n}\). This proves the lower bound in (2). Among sets of fixed volume, the centered ball minimizes the integral of \(|x|^2\) by elementary rearrangement; since \(\mathbb E|Y|^2=n\), this yields
\[
 L_K\ge \frac{\kappa_n^{-1/n}}{\sqrt{n+2}}\ \longrightarrow\ (2\pi e)^{-1/2}.
\]
The ball itself has \(\beta=n\kappa_n\), proving (2) and the stated necessary condition for near-minimizers.

### The isotropic constant alone does not characterize near-minimizers

The necessary condition on \(L_K\) in Theorem 2 is not sufficient. For a Cartesian product \(K=C\times E\) with both factors of positive dimension, the surface measure is supported on the two factor subspaces. On a normal from one factor the surface area element and central section both gain exactly the volume of the other factor. Thus
\[
  \frac{\beta(C\times E)}{\kappa_{n-1}}
   =\frac{\beta(C)}{\kappa_{\dim C-1}}
      +\frac{\beta(E)}{\kappa_{\dim E-1}}.
\]
Take \(C=[-1,1]^k\) and \(E=B_2^{n-k}\). The cube summand is \(2k\) and the ball summand is \((n-k)\kappa_{n-k}/\kappa_{n-k-1}\). If \(k=o(n)\), then \(L_K\to(2\pi e)^{-1/2}\), since after making both factors isotropic \(\log L_K\) is the dimension-weighted average of the two log constants. Nevertheless, for \(k/\sqrt n\to a\in(0,\infty)\) the normalized area tends to \(1+a\sqrt{2/\pi}\), and for \(\sqrt n\ll k\ll n\) it diverges. Near-minimal \(L_K\) therefore does not force near-minimal area.
