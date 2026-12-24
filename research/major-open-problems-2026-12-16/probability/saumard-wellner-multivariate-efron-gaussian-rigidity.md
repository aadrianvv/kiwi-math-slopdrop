# Exactly when multivariate Efron monotonicity survives

[Saumard–Wellner, Log-concavity and strong log-concavity: a review (2014), §7.2](https://arxiv.org/pdf/1404.5886#page=37) consider the following extension of Efron’s one-dimensional theorem. For independent log-concave vectors \(X_i\), and every vector test \(\Phi(x_1,\ldots,x_m)\) that is *separately Euclidean monotone*, should \(g(z)=\mathbb E[\Phi(X_1,\ldots,X_m)\mid \sum_iX_i=z]\) be Euclidean monotone? A map is Euclidean monotone when \(\langle f(y)-f(x),y-x\rangle\ge0\); this is not coordinatewise stochastic ordering on \(\mathbb R^d\). Their discussion following Lemma 7.2 already notes that the proposed statement fails for Gaussian inputs with different covariances. We characterize exactly which families of log-concave inputs have the universal property; the original counterexample is not new.

**Theorem.** Let \(X_1,\dots,X_m\) be independent log-concave vectors on \(\mathbb R^d\), allowing log-concave measures on affine subspaces. Set \(S=\sum_iX_i\) and let \(V\) be the linear space parallel to the affine span of its support. Discard deterministic inputs (adding their constants to \(S\)). Universal conditional monotonicity holds precisely in these cases:

* There is at most one remaining input, or \(\dim V\le1\).
* All remaining inputs have full-dimensional Gaussian laws in translates of the *same* \(V\), and their covariance matrices on \(V\) are positive scalar multiples of one matrix.

Here the universal property means that for every smooth globally Lipschitz separately Euclidean monotone vector test, the conditional expectation admits a monotone version on the relative interior of the support of \(S\). Necessity in particular applies to any demand for all integrable tests. Sufficiency holds for arbitrary separately monotone tests wherever the stated conditional expectations are finite (for \( \dim V=1\), in the usual version sense of Efron). No full-support, smooth-density, strict convexity or identical-law assumption is needed.

In particular, for two or more nondeterministic full-dimensional inputs in dimension at least two, the property holds **only for proportional-covariance Gaussians**, and non-Gaussian i.i.d. full-dimensional inputs cannot restore it. A targeted search for the full input-law classification found the previously stated Gaussian obstruction and scalar extensions (including [Saumard–Wellner (2018)](https://doi.org/10.1016/j.jmva.2018.03.005)), not this rigidity statement. The affine regression and characteristic-function tools used below are standard; the point is to extract the requisite transverse conditional independence from the universal inequality.

## 1. Skew tests locate every nondeterministic input in one common space

Write \(S\) centered, and center the \(X_i\); shifts do not change the property. Assume \(\dim V\ge2\). For any skew-adjoint \(J\) on \(V\), extended by zero on \(V^\perp\), the two tests \(\Phi=\pm Jx_i\) are separately monotone. Write \(M_i(z)=\mathbb E[X_i\mid S=z]\). Use a finite basis of skew-adjoint matrices and both signs, and intersect the full-measure sets on which their monotone conditional versions equal \(\pm JM_i\), with the set where \(M_i(z)\) belongs to the individual support span. For any two \(z,w\) in the resulting common set,
\[
\langle J(M_i(z)-M_i(w)),z-w\rangle=0
\]
for every skew \(J\), hence \(M_i(z)-M_i(w)\) is parallel to \(z-w\). The set spans \(V\) affinely. A scalar multiple fixed for one noncollinear triple is forced on every other point by a triangle with two of those reference points: compare the independent components of the increments around that triangle. Thus \(M_i(z)=c_i z+d_i\) almost surely. By centering \(d_i=0\), and independence gives
\[
\operatorname{Cov}(X_i)=\operatorname{Cov}(X_i,S)=c_i\operatorname{Cov}(S). \tag{1}
\]
A nondeterministic input has \(c_i>0\), hence covariance range \(V\) and full-dimensional law relative to \(V\). This proves both the common-space assertion and proportionality of covariances without any ambiguity from conditional representatives. Even if one restricts to strictly separately monotone tests, the same step follows by taking a sequence \(\epsilon\downarrow0\) in \(\pm Jx_i+\epsilon\sum_jx_j\).

Discard the deterministic inputs and identify \(V\) with \(\mathbb R^D\), \(D\ge2\). In the remaining necessity argument assume there are at least two inputs. Relative monotonicity in \(V\) follows by testing \(V\)-valued maps depending only on the orthogonal projections onto \(V\). Write \(K_i\) for the open interior of the support of \(X_i\) in \(V\), and choose its density continuous and positive on \(K_i\), zero outside. Full-dimensional log-concave densities have an exponential upper envelope \(f_i(x)\le C_i e^{-c_i\|x\|}\) (see [the same review, Theorem 5.1](https://arxiv.org/pdf/1404.5886#page=23)). On \(K=\sum_iK_i\) the density of \(S\) is positive, and this open set is the relative interior of its support (the support is the closure of the convex Minkowski sum). For bounded continuous or continuous linear-growth tests the conditional expectation from the convolution integral is continuous on \(K\): integrate the first \(m-1\) vectors freely and put \(x_m=z-\sum_{i<m}x_i\). The last density is continuous under \(z\)-variation at almost every tuple since the convex boundary is null and the sum of those free vectors is a surjective linear map. The remaining factors with their exponential tails dominate, including the linear-growth test on compact \(z\)-sets. Any monotone version therefore forces this canonical version to be monotone on \(K\), by approximation of each of the two arguments from a common full-measure set in the open set \(K\).

## 2. Universal tests force transverse conditional independence

Fix a unit \(e\in V\), write \(P=P_{e^\perp}\), and split \(X_i=L_i e+U_i\). For \(h\) a smooth compactly supported real test of the transverse tuple, and \(\delta>0\), use the two tests
\[
\Phi_\pm(x_1,\dots,x_m)
=e\!\left[\delta e\cdot\sum_i x_i\ \pm h(Px_1,\dots,Px_m)\right]+M\sum_i Px_i .
\]
They are globally Lipschitz and separately monotone for every sufficiently large \(M\): the derivative in any block, evaluated quadratically on \(a e+b\) with \(b\perp e\), is \(\delta a^2+M\|b\|^2\pm a\,D_i h(b)\), nonnegative by Cauchy–Schwarz and completion of the square. Strict positivity is available by choosing \(M\) larger. At a fixed transverse total \(t=Pz\), compare any two \(s\) with \(se+t\in K\). Conditional monotonicity in the direction \(e\), with both signs and then \(\delta\downarrow0\), says that \(\mathbb E[h((U_i)_i)\mid S=se+t]\) does not depend on \(s\). These tests separate probability laws. Hence \(\sum_iL_i\) and the tuple \((U_i)_i\) are conditionally independent given \(\sum_iU_i\).

Let \(D_i=PK_i\), nonempty open convex subsets of \(e^\perp\), and let \(m_i(u),v_i(u)\) be the conditional mean and variance of \(L_i\) given \(U_i=u\). They are continuous on \(D_i\): a fibre over an interior projection point has an interior point of \(K_i\), so the intersection of its line with \(\partial K_i\) consists of at most the two endpoints of the fibre interval. Indeed mixing any closure point on the line with the interior point gives an interior point on the same line. This gives pointwise convergence off the endpoints and exponential domination when integrating the first two moments on the fibre. Conditioning on the full transverse tuple makes the \(L_i\) independent by independence of the inputs. Consequently the conditional mean and variance identities are
\[
\sum_i m_i(u_i)=m_*\!\left(\sum_i u_i\right),\qquad
\sum_i v_i(u_i)=v_*\!\left(\sum_i u_i\right). \tag{2}
\]
Initially these hold almost surely, by the conditional independence just proved. The right sides, moments of the longitudinal total given the transverse total, are continuous on \(\sum_iD_i\): their joint moment numerators are finite sums of convolutions of the transverse densities and their first or second fibre-moment numerators. These functions are exponentially bounded and continuous off the null boundaries of the \(D_i\), so dominated convergence with the last transverse variable fixed by the sum works just as in §1. The transverse product density is positive on \(\prod_iD_i\), so (2) holds there pointwise.

For continuous functions on these open convex domains, \(\sum_i F_i(u_i)=G(\sum_i u_i)\) implies each \(F_i\) is affine with common linear part. In fact transfer a small vector \(h\) from a second variable to the first, comparing two tuples of equal sum. Fix the second variable in a small interior ball; the increment of the first function by \(h\) is independent of its location whenever both points lie in its domain. Exchanges in either direction identify the increment for every variable. Comparing two successive increments in interior balls shows that this continuous common increment is locally additive, hence linear there; subdivision of any segment in a convex domain gives the full affine identity. Applying this to (2) shows, for *every* direction \(e\), that the individual longitudinal conditional means and variances are affine in the transverse coordinate. Importantly, the variance need not be presumed constant at this stage: the projected domains may be bounded.

## 3. Affine transverse moments force a Gaussian law

For one of the vectors separately, the obtained property (all longitudinal conditional means and variances are affine in the transverse coordinate) is invariant under invertible affine changes of variables. To see it, for any nonzero direction of the transformed coordinates, the linear map giving its transverse projection has a one-dimensional kernel in the original coordinates. Conditioning on that map is equivalent to conditioning on the orthogonal projection perpendicular to that kernel. The new longitudinal linear functional is a scalar times the original longitudinal coordinate plus an affine function of the transverse coordinates; affine means and affine variances are preserved.

Whiten this vector \(X\) to mean zero and covariance \(I\). Each \(m_e(P_e X)\) is affine, so identity covariance makes its linear part zero (use covariance with \(P_eX\)) and centering makes its constant zero. For the characteristic function \(\varphi\), if \(\xi\perp e\),
\[
\partial_e\varphi(\xi)=i\,\mathbb E[(e\cdot X)e^{i\xi\cdot X}]=0 .
\]
Thus \(\varphi\) is constant on every sphere, which is connected in dimension at least two, and \(X\) is rotationally invariant by uniqueness of characteristic functions. The affine \(v_e\) is therefore even on its symmetric projected support, and hence constant there. It equals \(1\) by total variance and the vanishing conditional mean. Differentiating twice, \(\partial_e^2\varphi(\xi)=-\varphi(\xi)\) for \(\xi\perp e\). If \(\varphi(\xi)=F(\|\xi\|)\), this becomes \(F'(r)/r=-F(r)\) for \(r>0\). Since \(F(0)=1\), \(F(r)=e^{-r^2/2}\). Thus every input is Gaussian, with proportional covariances already proved in (1).

## 4. Sufficiency

If at most one input is nondeterministic, the conditional expectation is the original test with other inputs fixed. In dimension one, project the output onto the common line direction: separate Euclidean monotonicity becomes ordinary coordinatewise monotonicity of that scalar test, and classical Efron monotonicity applies to the log-concave scalar inputs. The orthogonal output components do not enter the test for monotonicity along the support line.

For proportional Gaussian covariances, write \(\Sigma_i=w_i\Sigma_{\rm tot}\) with \(w_i>0,\ \sum_iw_i=1\). The conditional Gaussian sample at sum \(z\) can be coupled simultaneously for all \(z\) as
\[
X_i(z)=\mu_i+w_i(z-\textstyle\sum_j\mu_j)+R_i,
\]
where the joint Gaussian residual \((R_i)\) is independent of \(S\). For any \(z,w\), replace the arguments of \(\Phi\) one at a time from the sample at \(w\) to the sample at \(z\), with the same residual. Each change is by \(w_i(z-w)\) with \(w_i>0\); that block’s monotonicity says the corresponding change in \(\Phi\) has nonnegative inner product with \(z-w\). Sum and take expectations, giving the required monotonicity.