# Closed simplicial depth: a nonnormal planar median and the expected deepest count

## 1. Statements and primary questions

Let \(X_1,\ldots,X_n\) be i.i.d. in \(\mathbb R^d\) with spherically symmetric probability density \(f\), smooth and rapidly decreasing with all derivatives (a smooth compactly supported density is also allowed), and \(f(0)>0\). Nondegenerate affine images give the corresponding elliptic statements. Set \(m=d+1\) and use the **closed** simplex depth
\[
 D_n(x)={\binom n m}^{-1}\sum_{i_1<\cdots<i_m}
       {\bf1}\{x\in\operatorname{conv}(X_{i_1},\ldots,X_{i_m})\},\qquad
 M_n=\max_{x\in\mathbb R^d}D_n(x).
\]
The median is any maximizer over the whole ambient space, not a maximizer constrained to be a data point. This maximum is attained, since \(D_n\) is upper semicontinuous and zero outside the sample hull.

For \(d\ge2\) define
\[
 k=(d-1)\mathbb E|X_1|^{-1},\qquad
 c_d=\frac{2^{-d}\Gamma(d/2)^2}{\pi\Gamma((d+1)/2)^2},\qquad
 A=m k^2 c_d,\quad L=m d k c_d,\quad \lambda_d=\frac{m d c_d}{2}.
\]
The coefficients \(k,A,L\) here are in spherical coordinates. Let \(G\) be a centered normal vector with covariance \(I_d/d\), and \(Y_*=(d/k)G\).

**Planar closed-median theorem.** In \(d=2\), let \(Z\) be independent of \(G\) with density \(f(0)e^{-\pi f(0)|z|^2}\) on the plane. Put \(B=9/4\). For every measurable choice \(\hat x_n\) of a maximizer,
\[
 \sqrt n\,\hat x_n\ \Longrightarrow\
        Y_*+Z\,{\bf1}_{\{A|Z|^2/2<B\}}. \tag{1}
\]
This distribution is **not normal**: the extra independent vector is bounded, nonconstant, and has an atom at zero with positive probability.

**Expected deepest count.** For \(d\ge3\),
\[
 n(M_n-D_n(0))\ \Longrightarrow\ \lambda_d\chi_d^2,
 \qquad
 \mathbb E M_n=2^{-d}+\frac{d\lambda_d}{n}+o(n^{-1}). \tag{2}
\]
For \(d=2\), with \(E\) independent of \(\chi_2^2\) and exponential of rate \(\pi f(0)\), the corresponding limits are
\[
 n(M_n-D_n(0))\ \Longrightarrow\
   \frac{3}{\pi^2}\chi_2^2+\bigl(B-AE/2\bigr)_+,\qquad
 \mathbb E M_n=\frac14+\frac{\mathcal C_2}{n}+o(n^{-1}), \tag{3}
\]
where
\[
 \mathcal C_2=\frac6{\pi^2}+ B-\frac{A}{2\pi f(0)}
                          \bigl(1-e^{-2\pi f(0)B/A}\bigr).
\]
The conclusions on expectation concern the **raw deepest count** after multiplying by \(\binom n{d+1}\). For example the correction in \(d=3\) is \(\frac9{16}\binom n4/n+o(n^3)\); for the standard bivariate normal, \(A=3/(2\pi)\) and the additional planar term in \(\mathcal C_2\) is \(9/4-\frac3{2\pi}(1-e^{-3\pi/2})\). In \(d=1\) the raw deepest closed count is exactly \(\lfloor(n-1)^2/4\rfloor+n-1\) almost surely: at the \(j\)-th ordered observation it is \((j-1)(n-j)+(n-1)\), and maxima between observations cannot be larger.

**Priority and scope.** [Arcones–Chen–Giné, *Ann. Statist.* 22 (1994), 1460–1477](https://doi.org/10.1214/aos/1176325637) prove the open-simplex CLT in Theorem 3.1, and give the closed-simplex CLT for d>2 and planar tightness in Remark 3.4. They explicitly leave planar convergence for **closed** simplices open at the end of that remark ([printed pp.1472–73, author-uploaded PDF page 13](https://www.researchgate.net/profile/Evarist-Gine/publication/38357593_Estimators_Related_to_U-Processes_with_Applications_to_Multivariate_Medians_Asymptotic_Normality/links/02e7e528e0e4200f24000000/Estimators-Related-to-U-Processes-with-Applications-to-Multivariate-Medians-Asymptotic-Normality.pdf#page=13)). They already identify the sample-point diagonal and relevant nearest-point scale. We obtain the planar limit in (1), and it is non-Gaussian. [Deza–Huang–Stephen–Terlaky, *Colourful Simplicial Depth*, Question 5.5](https://www.sfu.ca/~tstephen/Papers/csd.pdf#page=17), publicly circulated in 2005 and published in 2006, asks for the expected depth of the simplicial median for symmetric samples and explicitly uses closed simplices in §2.1. Equations (2)–(3) are second-order answers in the smooth spherical/elliptic families, not an exact finite-\(n\) formula in general or a classification of all centrally symmetric distributions. The first-order equivalence already follows from uniform consistency or the combinatorial upper bound discussed in that question. [Wendel’s formula](https://doi.org/10.7146/math.scand.a-10655) and [Wagner–Welzl (2001), Corollary 3.7](https://people.inf.ethz.ch/emo/PublFiles/ContAnalog_DCG26_01.pdf#page=12) give the fixed-center probability and the population equality criterion. [Jentsch–Nagy–Wendler, arXiv:2608.11131](https://arxiv.org/html/2608.11131v1) study fixed-point depth, including the degenerate \(n\)-rate at bivariate centers; it is not a maximization result. We do not assert anything about the separately used sample-only median or identify it with (1).

## 2. Angular projections and the quadratic coefficient

Write \(\sigma\) for uniform probability measure on the sphere. The direction of \(X-x\) has \(\sigma\)-density
\[
 p_x(u)=|\mathbb S^{d-1}|\int_0^\infty r^{d-1} f(x+ru)\,dr.
\]
Near \(x=0\) this is smooth with uniform derivative bounds in \(u\), equals one at zero, and has first derivative \(-k u\) there. The derivative follows by integration by parts in \(r\) using the radial profile of \(f\). The hypotheses allow all the differentiations and boundary limits in this formula.

For a fixed unit direction \(u\) and \(d\) independent uniform directions, the probability that the positive hull relation of the \(d+1\) vectors contains the origin is \(2^{-d}\): condition on the \(d\) remaining unoriented lines in general position and only one orientation choice works. For **two** fixed oriented directions \(u,v\) and the other \(d-1\) independent uniform directions the corresponding probability is
\[
 K(u,v)=2^{-(d-1)}\frac{\arccos(u\cdot v)}{\pi}\quad
 \text{for noncollinear }u,v. \tag{4}
\]
Indeed, the span of the remaining unoriented lines is an isotropic hyperplane. Its normal projections of \(u,v\) must have opposite sign, which has probability \(\arccos(u\cdot v)/\pi\) by rotational invariance in their two-plane. In that case choose the unique positive ratio for those normal projections to cancel; the resulting linear combination in the hyperplane has almost surely nonzero coordinates in the line basis. Exactly one of the \(2^{d-1}\) choices of line signs cancels those coordinates with positive weights. The exceptional collinear directions have no effect when integrated.

Let \(T\) be the first coordinate of a uniform sphere point. From (4),
\[
 \int K(u,v)v\,d\sigma(v)=-c_d u,\qquad
 c_d=\frac{2^{-(d-1)}}{\pi}\mathbb E[T\arcsin T].
\]
Integrate by parts against the density proportional to \((1-t^2)^{(d-3)/2}\) on \((-1,1)\) to obtain the displayed gamma formula. This identity also gives
\(\int\!\int K(u,v)(u\cdot x)(v\cdot x)\,d\sigma(u)d\sigma(v)=-c_d|x|^2/d\).

Let \(h_x\) be the closed containment kernel on \(m\) sample points, \(\rho(x)=P^m h_x\), and \(H_x(y)=P^{m-1}h_x(y,\cdot)\). For \(y\ne x\), \(H_x(y)=J(x,u_{y-x})\), where \(u_w=w/|w|\) and \(J(x,u)\) tests one fixed direction \(u\) and \(d\) independent directions of density \(p_x\). At \(x=0\) its value is \(2^{-d}\), and its derivative (with \(u\) fixed) is \(d k c_d u\) by (4). Its second \(x\)-derivative at zero is a bounded continuous matrix function of \(u\): for fixed \(u\), almost every tuple of remaining directions gives containment stable under small changes of \(u\), and dominated convergence applies after differentiating the densities. The third derivative in \(x\) is uniformly bounded independently of \(u\).

Similarly \(\rho(x)\) is the all-random integral against \(\prod_{j=1}^m p_x(u_j)\). Each term differentiating only one angular factor integrates to zero by the constant one-direction projection and preservation of total angular mass. Pairing two first derivatives instead gives, by (4),
\[
 \rho(x)=2^{-d}-\frac{A}{2}|x|^2+O(|x|^3),\qquad A=m k^2 c_d>0. \tag{5}
\]
The origin is the unique global maximizer: the equality case of Wagner–Welzl requires that every hyperplane through the point bisect the mass, whereas the hyperplane perpendicular to \(x\ne0\) through \(x\) does not bisect a spherical law with positive density near zero. Continuity follows by dominated convergence (a deterministic \(x\) almost surely is not on any simplex facet). Also \(\rho(x)\le m\,P(|X|\ge|x|)\to0\). Thus every region \(|x|\ge r>0\) has a strict population gap.

## 3. The canonical remainder and the closed diagonal

Use Hoeffding decomposition in the form
\[
 D_n(x)=\rho(x)+m(P_n-P)H_x+R_n(x),\qquad
 R_n(x)=\sum_{j=2}^m\binom m j\,U_{n,j}(\pi_j h_x).
\]
Here \(U_{n,j}\) is normalized over distinct \(j\)-tuples and \(\pi_j\) is the canonical \(j\)-coordinate projection. We need, for every fixed finite \(q\ge1\),
\[
 \|\sup_x |R_n(x)|\|_q=O(n^{-1}),\quad
 \lim_{r\downarrow0}\sup_{n\ge 2m}
 n\|\sup_{|x|\le r}|R_n(x)-R_n(0)|\|_q=0,\quad
 \|\sup_x|D_n(x)-\rho(x)|\|_q=O(n^{-1/2}). \tag{6}
\]
Here is a direct verification of these standard type of U-process bounds [compare Arcones–Giné (1993)](https://doi.org/10.1214/aop/1176989128). The \(\{h_x\}\) have finite VC dimension: for finitely many input simplices their membership patterns are the cells of an arrangement with a bounded number of defining hyperplanes per simplex, giving polynomial growth. This applies also to degenerate simplices by including the hyperplanes for their affine hulls and their relative boundaries. Thus the class has uniform polynomial \(L^2\) covering numbers under every probability measure. The projected classes and their fixed-center increments have the same type of entropy bound. Indeed each projection is a fixed finite sum of conditional averages; by Jensen their \(L^2(Q)\) distances are controlled by the \(L^2\) distance of the original kernels under the mixture of the corresponding marginal-\(Q\) and independent-\(P\) product measures.

For a canonical \(j\)-kernel, average over partitions of the \(n\) indices into \(j\) independent groups of sizes \(\lfloor n/j\rfloor\), ignoring the bounded number left over. The average of the product-group empirical integral equals \(U_{n,j}\), since each distinct ordered tuple is equally likely to occur. Jensen and iterated symmetrization in the \(j\) groups reduce the \(L^q\) supremum after rescaling by \(n^{j/2}\) to a constant times the norm of a normalized order-\(j\) Rademacher chaos. Conditionally on the data in the groups its increments have \(L^p\) norms at most \((p-1)^{j/2}\) times their \(L^2(Q)\) metric for \(p\ge2\), with \(Q\) the product empirical law, by Rademacher hypercontractivity and orthogonality. A dyadic-net chaining bound is therefore a constant times \(\int_0^{C\Delta}(1+|\log u|)^{j/2}\,du\) for bounded \(\Delta=\sup_g\|g\|_{L^2(Q)}\) (include the zero kernel). At each level this follows by taking \(p\) to be the larger of \(q,2\) and the log of the number of increments, then summing the geometric net radii. This proves the global bounds for every \(j\), including \(j=1\) for the last assertion in (6).

For the local assertion, \(|h_x-h_0|\) for \(|x|\le r\) is bounded by the indicator that the simplex boundary comes within distance \(r\) of zero. That envelope tends to zero in \(L^2(P^m)\) by absolute continuity. The sum of its conditional averages is an envelope \(E_{r,j}\) for the projected increments, with \(P^j E_{r,j}^2\to0\) by Jensen. The conditional metric radius satisfies \(\mathbb E\Delta^2\le\mathbb E Q E_{r,j}^2=P^j E_{r,j}^2\) uniformly in the sample size. It is bounded, so the entropy integral tends to zero in every fixed finite moment. This proves (6). Suprema involved can be taken in the completed probability spaces (the kernels and parameter are Borel on Euclidean spaces).

At \(x=y\), the original \(H_x(y)\) equals **one**, because the query point is a vertex of the closed simplex. Extend \(J(x,u_{y-x})\) to \(x=y\) using a fixed arbitrary direction instead, and call the resulting function \(H^\circ_x(y)\). At deterministic \(x\), their population integrals are identical. With almost surely distinct observations,
\[
 m(P_n-P)(H_x-H_x^\circ)
    =\frac mn\,{\bf1}_{\{x\in\{X_i\}\}}\,(1-H_x^\circ(x)). \tag{7}
\]
In particular this term is between 0 and \(m/n\), and its multiplier on a root-\(n\) bounded neighborhood tends uniformly to \(B_d=m(1-2^{-d})\) after multiplication by \(n\).

For \(y\ne0\), write \(S_x(y)=H^\circ_x(y)-2^{-d}-d k c_d\,x\cdot u_y\). The angular expansions above, and
\(|u_{y-x}-u_y|\le C\min(1,|x|/|y|)\) (also allowing the chosen value at \(y=x\)), give
\[
 |S_x(y)|\le C |x|^2\left(1+\frac{1}{|y|\vee|x|}\right) \quad(x\ne0). \tag{8}
\]
For \(|y|>\eta>0\), \(S_x(y)=\frac12 x^T H(y)x+o(|x|^2)\) uniformly as \(x\to0\), with \(H\) bounded on that set. This follows by Taylor expanding the unit-vector map there, and by uniform continuity of the angular second derivative on the sphere.

At scale \(|x|\le K/\sqrt n\) for fixed \(K>0\), the far part of \(n(P_n-P)S_x\) is uniformly \(o_{\Pr}(1)\) by the bounded empirical Hessian and the uniform Taylor remainder. On \(|y|\le\eta\), use the monotonicity of \(s^2/(|y|\vee s)\) to bound its supremum in expectation by
\[
 C K^2 (P_n+P)\!\left[{\bf1}_{\{|y|\le\eta\}}
      \left(1+\frac1{|y|\vee (K/\sqrt n)}\right)\right],
\]
whose expectation is \(O_K(\eta^{d-1})\) for \(d\ge2\), uniformly in \(n\). Let \(\eta\downarrow0\). With \(G_n=\sqrt n\,P_n u_X\), (5)–(7) give the uniform local expansion
\[
 n\{D_n(y/\sqrt n)-D_n(0)\}
 = L G_n\cdot y-\frac A2|y|^2
   +B_d\,{\bf1}_{\{y\in\{\sqrt n X_i\}\}}+o_{\Pr}(1),
 \qquad |y|\le K. \tag{9}
\]
The error is uniform including at the marked points, not just at deterministic query points.

## 4. Root-\(n\) localization and uniform integrability

We provide the expectation justification because a distributional limit alone is insufficient for the 2005 question. The last bound in (6), at any \(q>2\), and the strict population gap outside a fixed small radius \(r\) show that with probability \(1-o(1/n)\) no maximizer is outside that ball. We can use (5) there with \(\rho(x)-\rho(0)\le -a|x|^2\), for one \(a>0\).

Set \(t_n=n^{-1/2}\). On \(t_n\le|x|\le r\), bound the near-\(y\) part of \(|(P_n-P)S_x|/|x|^2\) by \(C(P_n+P)Z_{n,\eta}\), with \(Z_{n,\eta}={\bf1}_{\{|y|\le\eta\}}(1+1/(|y|\vee t_n))\). Its mean is \(O(\eta^{d-1})\) uniformly, the bound is \(1+\sqrt n\) and its variance is \(O(\sqrt n)\) by boundedness times its mean. For any fixed margin, Bernstein’s inequality gives probability \(O(e^{-c\sqrt n})\) that the empirical mean exceeds its mean by that margin. Choose \(\eta\) small; then take \(r\) small to dominate the uniform far Taylor remainder, and use concentration of the bounded far empirical Hessian. With another exceptional event of probability \(o(1/n)\) removed, the whole projection remainder times \(m\) is at most \(a|x|^2/2\) on this range. For \(|x|\le t_n\), (8) gives directly that \(n|(P_n-P)S_x|\) is bounded by a fixed constant outside probability \(O(e^{-c\sqrt n})\), by the same Bernstein argument for \(1+1/(|y|\vee t_n)\) without the truncation to \(|y|\le\eta\); its mean is uniformly bounded because \(d\ge2\). The closed diagonal (7) always contributes at most \(m/n\).

On the resulting good event and for \(t_n\le |x|\le r\), the improvement is at most
\[
 -\tfrac a2 |x|^2 +L |P_n u_X|\,|x|+m/n+2\sup_z|R_n(z)|.
\]
Together with the \(|x|\le t_n\) bound, this proves tightness of \(\sqrt n\) times the distance of every maximizer from zero, and bounds the nonnegative \(n(M_n-D_n(0))\) on the good event by a constant times
\(1+|G_n|^2+n\sup_z |R_n(z)|\). This dominating family has bounded moments of every fixed finite order by bounded independent directions and (6). On the bad event the gain is at most \(n\), so its expected contribution tends to zero. Thus \(n(M_n-D_n(0))\) is uniformly integrable.

## 5. The limiting argmax and its gain

The angular central limit theorem gives \(G_n\Rightarrow G\). Write the smooth quadratic in (9) as
\[
 q_n(y)=\frac A2 |Y_n^*|^2-\frac A2 |y-Y_n^*|^2,\qquad
 Y_n^*=(L/A)G_n=(d/k)G_n .
\]
If \(d\ge3\), for every fixed \(K\) the probability of even one sample point in \(\{|x|\le K/\sqrt n\}\) is \(O(n^{1-d/2})\to0\). By (9) and tightness of the maximizers, the gain therefore has the limit \(A|Y_*|^2/2=\lambda_d\chi_d^2\). The corresponding Gaussian location limit agrees with the classical \(d>2\) theory. Since \(\mathbb E D_n(0)=2^{-d}\) and the gain is uniformly integrable, (2) follows.

In \(d=2\), the point measure \(\Pi_n=\sum_i\delta_{\sqrt n X_i}\) converges jointly with \(G_n\) to a homogeneous Poisson point process \(\Pi\) of intensity \(f(0)\) and an independent \(G\). For clarity, for compactly supported nonnegative continuous \(g\) and \(t\in\mathbb R^2\) the joint Laplace–Fourier transform is
\[
 \left(\mathbb E\,e^{it\cdot u_X/\sqrt n-g(\sqrt n X)}\right)^n
 \longrightarrow
 \exp\!\left(-|t|^2/4-f(0)\int_{\mathbb R^2}(1-e^{-g(y)})\,dy\right).
\]
Indeed the Poisson correction comes from a set of probability \(O(1/n)\), on which the direction exponential differs from one by \(O(n^{-1/2})\). This proves joint convergence of the vector and the local spatial process, not just an independent fixed-point limit. It also yields stable convergence relative to the original sample sequence if desired: deleting any fixed finite number of observations does not change the limits and leaves an independent tail sample, and approximation by the finite-observation sigma-fields gives the stable version.

On any large compact ball the smooth quadratic has its unique unmarked maximizer at \(Y_n^*\) when that point is inside. Among marks its largest value is attained at a nearest mark to \(Y_n^*\). In the limiting process, \(Y_*\) has a unique nearest mark almost surely, and the squared distance is not at the threshold \(2B/A\) almost surely. Thus the limiting maximum of the smooth quadratic plus the mark bonus is attained at \(Y_*\) if no mark beats its value, and otherwise at its nearest mark. This remains valid for the actual locally uniformly perturbed objective (9): on a bounded ball, point-measure convergence with distinct marks gives convergence and matching of the finite lists of marks away from the ball boundary. If the unmarked quadratic wins by a positive margin, every maximizer approaches its strict smooth maximizer. If the nearest mark wins, it has a positive margin over the unmarked value and over every other mark in that finite list, and every maximizer approaches that mark. One can choose the ball away from marks and let its radius tend to infinity using the localization already proved, tightness of \(Y_n^*\), and finiteness of the possible winning radius \(\sqrt{2B/A}\). This gives both argmax and value convergence.

Conditional on \(Y_*\), stationarity of the independent Poisson process gives the offset \(Z\) to its nearest mark the same law as at the origin. Its squared norm has survival \(e^{-\pi f(0)s}\); its angle is independent uniform, giving exactly the density in (1) and independence from \(Y_*\). The extra gain is \((B-A|Z|^2/2)_+\). Independently of it, \(A|Y_*|^2/2\) has law \((3/\pi^2)\chi_2^2\). Taking expectations via uniform integrability gives (3). Finally, a one-dimensional projection of \(Z{\bf1}_{A|Z|^2/2<B}\) has positive variance and bounded support. If its independent sum with the corresponding Gaussian projection of \(Y_*\) were Gaussian, division of characteristic functions would make that bounded projection Gaussian with the difference of the variances. This is impossible, establishing the nonnormal limit in (1) for the closed-simplex planar convergence question.
