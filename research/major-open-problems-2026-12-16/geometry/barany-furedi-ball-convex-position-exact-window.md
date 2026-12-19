# Sharp Bárány–Füredi threshold for convex position in a high-dimensional ball

**Original question.** Bárány and Füredi, *On the shape of the convex hull of random points*, PTRF **77** (1988), 231–240, [printed p. 232](https://www.renyi.hu/~barany/cikkek/30.pdf#page=2), proved a lower bound at sample size \(c2^{d/2}\) and an upper bound at \(c d^{3/4}2^{d/2}\) for the probability of convex position (Theorems 1.1–1.2). They proposed a threshold scale of order \(d^{1/2}2^{d/2}\). The scale is instead \(d^{3/4}2^{d/2}\), with the exact limiting probability and a process-level description in terms of the innermost sampled points. This concerns their 1-convexity question only, not \(k\)-neighborliness. The exact finite mean-volume integral used below is known (see §1); the new steps are its critical asymptotic and the matching conditional geometric transition.

**Theorem.** Let \(X_1,\ldots,X_N\) be independent uniform points in the Euclidean unit ball \(B^d\), where \(N=N_d\). Suppose
\[
  \frac{N}{d^{3/4}2^{d/2}}\longrightarrow C\in(0,\infty),
  \qquad \Lambda=\frac{e C^2}{\sqrt{2\pi}}.
\]
Write \(P_{N,d}=[X_1,\ldots,X_N]\) and let \(I_d\) be the set of indices of points that are not vertices of \(P_{N,d}\). Then
\[
 \mathbb E\big|I_d\mathbin{\triangle}\{i:N\|X_i\|^d<\Lambda\}\big|
   \longrightarrow0.
\]
In particular, \(N-f_0(P_{N,d})\) converges in law to \(\operatorname{Poisson}(\Lambda)\), its mean converges to \(\Lambda\), and \(\mathbb P(f_0(P_{N,d})=N)\to e^{-\Lambda}\). When the displayed sample-size ratio tends to zero or infinity, this probability tends to one or zero, respectively.

## 1. Mean number of nonvertices at the critical scale

Put \(n=N-1\), let \(\kappa_j\) be the volume of \(B^j\), and set \(c_d=\kappa_{d-1}/\kappa_d\sim\sqrt{d/(2\pi)}\). For \(0<h<1\), let the cap mass and its relative first-order approximation be
\[
 p_d(h)=c_d\int_h^1(1-t^2)^{(d-1)/2}\,dt,
 \qquad
 R_d(h)=\frac{(d+1)h p_d(h)}{c_d(1-h^2)^{(d+1)/2}}.
\]
In the derivative integral for \(p_d\), replacing its factor \(1/t\) by 1 or \(1/h\) gives \(h\le R_d(h)\le1\). Two integrations by parts give, uniformly for \(1/2\le h<1\),
\[
 R_d(h)=1-\frac{1-h^2}{(d+3)h^2}+O(d^{-2}).                  \tag{1}
\]
Indeed, after the leading term for \(p_d(h)/c_d\), the subtracted term is \((d+1)^{-1}\int_h^1 (1-t^2)^{(d+1)/2}t^{-2}\,dt\). Integrating it by parts gives leading value \((1-h^2)^{(d+3)/2}/[(d+3)h^3]\) for the integral, with remainder at most \(3(1-h^2)^{(d+5)/2}/[(d+3)(d+5)h^5]\).

By conditioning on one point, \(\mathbb E|I_d|=N\,\mathbb E|P_{n,d}|/\kappa_d\), where volume is \(d\)-dimensional. We supply the normalization of the standard signed-facet integral (see [Kabluchko–Temesvari–Thäle, Remark 2.12 and Corollary 3.1](https://arxiv.org/pdf/1707.02253#page=8)). Almost surely the polytope is full dimensional and simplicial for the \(n\) in question. The divergence theorem gives the sum of the signed pyramid volumes \(\sum_F h_F |F|_{d-1}/d\), valid with or without the origin in the polytope. Uniquely parametrize a tuple's affine hyperplane (off a null set) as \(\{y:y\cdot u=h\}\) with \(h>0\). Its facet contribution has positive sign if the short cap is empty, and negative sign if its complementary half-space is empty. The affine Blaschke–Petkantschin factor for the \(d\) vertices is \((d-1)!\) times their \((d-1)\)-simplex volume, with surface measure \(d\kappa_d\) in \(u\) and Lebesgue measure in \(h>0\); equivalently one may use unoriented normals and signed heights.

If \(Y_1,\ldots,Y_d\) are independent uniforms in \(B^{d-1}\), the expected squared volume of their simplex is
\[
 \frac{d!}{((d-1)!)^2(d+1)^{d-1}} .
\]
In fact the square of its augmented-column determinant has expectation \(d!\det \mathbb E[(Y_1,1)(Y_1,1)^{\mathsf T}]\), by determinant expansion and column independence, and the latter moment matrix is \(\operatorname{diag}((d+1)^{-1}I_{d-1},1)\). Scaling the \(d\) slice measures and the squared simplex by the slice radius \(\sqrt{1-h^2}\) gives
\[
 \frac{\mathbb E|P_{n,d}|}{\kappa_d}
 = \binom nd\frac{d c_d^{\,d}}{(d+1)^{d-1}}
 \int_0^1 h(1-h^2)^{(d-1)(d+2)/2}
       \big[(1-p_d(h))^{n-d}-p_d(h)^{n-d}\big]\,dh.         \tag{2}
\]
The term \(p_d(h)^{n-d}\) is at most \(2^{-n+d}\); even after multiplication by the prefactor and \(N\) it gives \(o(1)\). Thus no origin-containment conditioning is needed for the mean.

Change variable \(b=p_d(h)\) in the remaining term. The derivative removes exponent \((d-1)/2\); the remaining power of \(1-h^2\) is \((d^2-1)/2\), which is converted by the definition of \(R_d\) to \(b^{d-1}\) times the appropriate \(h,R_d\) factors. Since \(d\binom nd\mathrm B(d,n-d+1)=1\), if \(B\sim\operatorname{Beta}(d,n-d+1)\), then
\[
 \mathbb E|I_d|
   =\mathbb E\big[N h^d R_d(h)^{1-d}\mathbf1_{\{B<1/2\}}\big]+o(1),
 \qquad h=p_d^{-1}(B)\quad(B<1/2).                        \tag{3}
\]
The inverse need not be defined on the complement, where the integrand is zero.

The mean and variance of this beta law imply \(nB/d\to1\) in probability. Comparing the cap values at \(h=1/2\) and \(h=9/10\) first puts \(h\) between them with probability tending to one. Taking logarithms of the cap formula there gives \(h^2=1/2+O_{\mathbb P}((\log d)/d)\). Thus \((h\sqrt{1-h^2})^d=2^{-d}(1+o_{\mathbb P}(1))\), (1) gives \(R_d(h)^{1-d}\to e\), and
\[
 N h^d=(h\sqrt{1-h^2})^d\frac{Nc_d R_d(h)}{(d+1)B}
                              \frac{\sqrt{1-h^2}}h
       \longrightarrow \frac{C^2}{\sqrt{2\pi}}
 \quad\text{in probability}.
\]
For uniform integrability on \(h\ge1/2\), use \(h\sqrt{1-h^2}\le1/2\) and \(R_d(h)^{1-d}=O(1)\) from (1). The integrand in (3) is bounded by a constant times \(d/(nB)\), whose second moments are bounded because \(\mathbb E B^{-2}=n(n-1)/[(d-1)(d-2)]\). On \(h<1/2\), the integrand is at most \(N\) by \(R_d(h)\ge h\). This event is contained in \(\{B>p_d(1/2)\}\); representing \(B\) as the \(d\)-th of \(n\) uniform order statistics gives probability at most \(\exp(-c n p_d(1/2))\) by a binomial Chernoff bound, as \(np_d(1/2)\) grows exponentially in \(d\). Consequently
\[
                   \mathbb E|I_d|\longrightarrow\Lambda. \tag{4}
\]

## 2. A fixed inserted point below the radial threshold is not a vertex

Fix \(s\in(0,\Lambda)\). Insert \(x=r e_1\) among \(n\) independent uniforms \(Y_i=(u_i,V_i)\) in \(B^d\), with \(r=(s/N)^{1/d}\). Set
\[
 \gamma_d=\frac{dr}{1-r^2},\qquad b_i=\gamma_d(r-u_i),
 \qquad A=\frac{C^2}{s\sqrt{2\pi}}.
\]
On each fixed bounded interval of \(b\),
\[
                 \frac nd\,\mathbb P(b_i\le b)\longrightarrow A e^b
                 \quad\text{uniformly}.                  \tag{5}
\]
For the constant, \(r^2=\tfrac12\exp\{2\log(s/(Cd^{3/4}))/d+o(1/d)\}\), so \((1-r^2)^{(d+1)/2}=2^{-(d+1)/2}Cd^{3/4}(1+o(1))/s\). Inserting this in \(p_d(r)\sim (1-r^2)^{(d+1)/2}/(r\sqrt{2\pi d})\) gives \(n p_d(r)/d\to A\). Replacing \(r\) by \(r-b/\gamma_d\) adds \(b+o(1)\) to the logarithm of \((1-r^2)^{(d+1)/2}\) uniformly in bounded \(b\), and leaves the other factors asymptotically unchanged.

Use only the points with \(-L\le b_i\le L\), for a fixed sufficiently large \(L\) chosen below. Their number \(M\) is \(O_{\mathbb P}(d)\) by (5); indeed \(M/d\) converges to \(A(e^L-e^{-L})\) by its binomial variance bound. Conditionally on the longitudinal coordinates, couple the transverse vectors as
\[
   V_i=q_i T_i G_i/\|G_i\|,\qquad
   q_i=\sqrt{1-u_i^2},\qquad T_i=U_i^{1/(d-1)},
\]
where the \(G_i\) are independent standard Gaussians in \(\mathbb R^{d-1}\), the \(U_i\) are independent uniforms on \((0,1)\), and these variables are independent of all \(b_i\). Put \(q_0=\sqrt{1-r^2}\). Uniformly in the band \(q_i/q_0=1+O(L/d)\). The maximum over the band of the errors \(|T_i-1|\) and \(|\|G_i\|/\sqrt d-1|\) tends to zero in probability by standard fixed-relative-error exponential concentration of uniform radii and chi-square norms, followed by a union bound.

The origin lies in the interior of \([Y_1,\ldots,Y_n]\) with probability tending to one, by Wendel's formula \(2^{1-n}\sum_{j=0}^{d-1}\binom{n-1}{j}\) for the complement. This uses the symmetry and absolute continuity of uniform ball points. If \(x\) were a vertex, strict separation from the background hull would have a positive first normal coordinate, since the support of the hull in that direction is nonnegative, whereas the support value at \(x\) must be strictly larger. Normalize that coordinate to 1 and call the other coordinates \(v\). The condition \(u_i+v\cdot V_i<r\) then implies, with \(w=\gamma_d q_0 v/\sqrt d\),
\[
   G_i\cdot w < b_i\,\frac{\|G_i\|}{\sqrt d}\frac{q_0}{q_i}T_i^{-1}
          \ \le\ b_i+\epsilon \qquad (-L\le b_i\le L),     \tag{6}
\]
on an event of probability tending to one, for any fixed \(\epsilon>0\). The inequality also holds for negative \(b_i\), as follows from the uniform absolute error using the bounded band.

To rule out (6), let \(B_i=b_i+\epsilon\) in the band and set \(Q_B=\{z\in\mathbb R^M:z_i\ge0,\ \sum_i B_i z_i\le0\}\). Any nonzero \(z\in Q_B\cap\ker G^{\mathsf T}\), where \(G\) has rows \(G_i\), rules out the strict inequalities by summing them with coefficients \(z_i\). Conditionally on \(B\), this kernel is Haar of codimension \(d-1\) when \(M\ge d-1\). Its unconditional intersection probability with \(Q_B\) can be bounded before intersecting with the high-probability norm/containment events in (6); there is no conditional-independence claim for those events. The polar of \(Q_B\) is the finitely generated closed cone \(\mathbb R_-^M+\mathbb R_+ B\). Thus its statistical dimension, the mean squared Gaussian distance to the polar, is
\[
 \delta(Q_B)=\mathbb E_H\inf_{\lambda\ge0}
       \sum_{i:\,|b_i|\le L}(H_i-\lambda(b_i+\epsilon))_+^2,  \tag{7}
\]
where \(H_i\) are independent standard real Gaussians independent of the \(b_i\).

For fixed \(L\ge2\) and \(0<\epsilon<1/2\), (7) divided by \(d\) converges in probability to
\[
   \inf_{\lambda\ge0}
         A\int_{-L}^L e^b\,\mathbb E(H-\lambda(b+\epsilon))_+^2\,db.          \tag{8}
\]
Here are details on the empirical infimum. For each fixed \(\lambda\), the summands in (7) before taking expectation are independent with the band indicator, and their sum divided by \(d\) has variance \(O(1/d)\) by (5) and the Gaussian fourth moment. Its mean converges to the corresponding integral by the weak convergence on the band following from (5). On compact \(\lambda\)-intervals a bound for the empirical Lipschitz constant is a fixed constant times \(d^{-1}\sum_{|b_i|\le L}(1+|H_i|)\), tight by (5); a finite mesh yields uniform convergence in probability. A fixed fraction of \(d\) summands have \(b_i\in[-2,-1]\) and \(H_i\ge0\), with probability tending to one by the same variance estimate for indicators. Their contribution is at least a constant times \(d\lambda^2\), uniformly in \(\lambda\). This bounds the minimizers with probability tending to one, after comparison with the tight value at zero. The deterministic integral obeys the corresponding coercive bound. The empirical infimum is nonnegative and bounded by the value at zero, whose normalized second moments are bounded. Hence convergence holds in \(L^1\) as well, and taking conditional expectation in the \(H_i\) proves (8).

For \(\lambda>0\) the whole-line integral is explicit:
\[
 A\int_{\mathbb R}e^b\,\mathbb E(H-\lambda(b+\epsilon))_+^2\,db
           =2A e^{-\epsilon}\lambda^2 e^{1/(2\lambda^2)}.                \tag{9}
\]
Integrate in \(b\) first, with \(z=H/\lambda-b-\epsilon\in(0,\infty)\), then use \(\int_0^\infty z^2e^{-z}dz=2\) and the Gaussian moment-generating function. The minimum, attained at \(\lambda=1/\sqrt2\), is \(Ae^{1-\epsilon}\). Since \(Ae=\Lambda/s>1\), choose \(\epsilon>0\) small so this minimum is greater than 1. Then a finite \(L\) has (8) greater than 1 as well. In fact, a fixed negative subband bounds minimizers at infinity, while the value of the truncated integral at \(\lambda=0\) grows unboundedly in \(L\), so a fixed sufficiently large truncation excludes a neighborhood of zero by continuity. On the remaining compact positive interval the truncated integrals converge uniformly to (9), by monotone continuous convergence.

With probability tending to one, \(\delta(Q_B)>d(1+\eta)\) for some \(\eta>0\) and \(M=O(d)\). In particular \(M>d-1\). For a non-subspace cone \(Q\), the conic Crofton formula and parity identity give that a Haar subspace of codimension \(d-1\) intersects it nontrivially with probability at least \(1-2\mathbb P(V_Q\le d-1)\), with \(V_Q\) its intrinsic-volume random index; see [Amelunxen–Lotz–McCoy–Tropp, (5.9)–(5.10)](https://arxiv.org/pdf/1303.6672). The mean of \(V_Q\) is \(\delta(Q)\) and its variance is at most \(2\delta(Q)\) by [McCoy–Tropp, Theorem 4.5](https://arxiv.org/pdf/1308.5265). Since \(\delta(Q_B)\le M=O(d)\), Chebyshev gives probability tending to one of a nonzero intersection for \(Q_B\) on this event. (Here the cone is nontrivial and pointed, so it is not a subspace.) This rules out (6) and proves that the inserted point is a nonvertex with probability tending to one for every fixed \(s<\Lambda\).

## 3. Match all nonvertices

The \(N\) radial masses \(\|X_i\|^d\) are independent uniforms on \((0,1)\). Let \(J_d=\{i:N\|X_i\|^d<\Lambda\}\). Its cardinality is \(\operatorname{Bin}(N,\Lambda/N)\) for all sufficiently large \(d\), with mean exactly \(\Lambda\). By exchangeability, polar conditioning and rotation invariance,
\[
 \mathbb E|J_d\setminus I_d|=\int_0^\Lambda
  \mathbb P\big((s/N)^{1/d}e_1\text{ is a vertex when inserted}\big)\,ds
  \longrightarrow0
\]
by §2 and bounded convergence. Equation (4) then gives
\(\mathbb E|I_d\setminus J_d|=\mathbb E|I_d|-\mathbb E|J_d|+\mathbb E|J_d\setminus I_d|\to0\).
The symmetric difference is therefore empty with probability tending to one. The binomial limit proves the Poisson and convex-position statements. Finally, convex position is hereditary under taking subsets, so its probability decreases in \(N\); comparison with fixed \(C>0\) followed by \(C\downarrow0\) or \(C\uparrow\infty\) gives the assertions outside the critical scale.
