# The Marcus–Minc permanent maximum for two eigenvalues of divisible multiplicity

Research proof, December 2026. This is a scoped result on the 1965 Marcus–Minc problem, not a solution for arbitrary spectra. The larger eigenvalue may have any multiplicity dividing the size; both eigenvalues are arbitrary nonnegative numbers. For multiplicities not dividing the size, we give a uniform quantitative approximation, not an exact formula.

## 1. Statement and scope

Write \(M_{n,r}(a,b)\) for the largest permanent of a Hermitian matrix whose spectrum consists of \(r\) copies of \(a\) and \(n-r\) copies of \(b\), where \(a>b\geq 0\), \(1\leq r\leq n\). Write \(d=a-b>0\), \(m=n/r\), \(q=\lfloor m\rfloor\), and \(s=n-rq\). With \(T\) exponentially distributed with mean \(1\), put
\[
 F(t)=\log\mathbb E\left(b+\frac{d}{t}T\right)^t,\qquad t>0.
\]
Then
\[
 \exp\!\big((r-s)F(q)+sF(q+1)\big)\ \leq\ M_{n,r}(a,b)\ \leq\ \exp\!\big(rF(m)\big).                    \tag{1}
\]
The upper bound is attained if and only if \(r\mid n\). When \(m\) is an integer the exact value is
\[
 \boxed{M_{n,r}(a,b)=
 \left[\sum_{k=0}^m \binom{m}{k}k!\,b^{m-k}(d/m)^k\right]^r.}                                             \tag{2}
\]
The complete set of maximizers in this case consists of
\[
 bI_n+\frac{d}{m}\,D\Pi\big(\operatorname{diag}(J_m,\ldots,J_m)\big)\Pi^*D^* ,
\]
where \(J_m\) is the all-ones matrix, there are \(r\) blocks, \(\Pi\) is a permutation matrix and \(D\) is diagonal unitary. The same bounds and claims hold on the real orthogonal orbit, with diagonal signs instead of phases. The conclusion includes \(b=0\); a scalar orbit is trivial.

More quantitatively,
\[
 0\leq rF(m)-\log M_{n,r}(a,b)
 \leq \frac{r(s/r)(1-s/r)}{2q^2}\leq\frac{r}{8q^2}.                                                    \tag{3}
\]
Thus the upper bound in (1) is a multiplicative equivalent uniformly over \(a>b\geq 0\) whenever \(r^3/n^2\to 0\), without any divisibility restriction.

**Priority.** The question asks for the largest permanent on a unitary orbit of a positive semidefinite matrix; see [Marcus–Minc, *Permanents* (1965)](https://doi.org/10.1080/00029890.1965.11970575), and its explicit statement and prior results in [Zhang, §7, PDF p. 12](https://arxiv.org/pdf/1608.02844#page=12). The one-exceptional-eigenvalue problem, including the rank-one case \(r=1\), and a distinct general algorithmic approach are already in [Holden, MI-16, Part II](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/eb7c9d64f91757a82fbe9167e80ab9c1b7f36c22/matrix-inequalities-and-norms/MI-16/solution.pdf); the corank-one case is not claimed here. The \(3\)-by-\(3\) maximum was solved on the real orbit by [Drew and Johnson (1989)](https://doi.org/10.1080/03081088908817947) and on the Hermitian orbit by [Hu (1996)](https://doi.org/10.1016/0024-3795(94)00121-9). [Grone, Johnson, Sá and Wolkowicz (1986)](https://www.math.uwaterloo.ca/~hwolkowi/henry/reports/PAPER10.pdf) give a necessary stationarity condition on a general orbit, not an exact maximum for this family. [Lavi's bounded-rank stochastic maximum](https://arxiv.org/abs/2609.27911) concerns a distinct entrywise-nonnegative class and exhibits a related balanced-block pattern. An arbitrary Hermitian matrix on the present orbit can have signed or complex entries, and for \(b>0\) even the distinct two-value orbit in this note has full matrix rank. The result here is the general divisible repeated-multiplicity formula and optimizer rigidity on the unrestricted Hermitian orbit, together with (1), (3).

## 2. The Gaussian and concavity bound

Write \(A=bI_n+dP\), with \(P=VV^*\) and \(V^*V=I_r\). For \(c_i=P_{ii}>0\) let the \(i\)-th row of \(V\) be \(\sqrt{c_i}u_i^*\), with \(|u_i|=1\); zero \(c_i\) means a zero row. Thus \(0\leq c_i\leq 1\), \(\sum_i c_i=r\), and \(\sum_{i:c_i>0}c_i u_i u_i^*=I_r\). Use standard complex Gaussians with one-coordinate density \(\pi^{-1}e^{-|z|^2}\). For independent \(Z\in\mathbb C^r\), \(W\in\mathbb C^n\) of this law, \(X=\sqrt b\,W+\sqrt d\,VZ\) has covariance \(A\). Complex Gaussian pairings yield \(\mathbb E\prod_i|X_i|^2=\operatorname{per}(A)\): pair every \(X_i\) with one of the conjugate coordinates and sum over all permutations. Conditioning on \(Z\) therefore gives
\[
 \operatorname{per}(A)=b^{\#\{i:c_i=0\}}\,
 \pi^{-r}\int_{\mathbb C^r}e^{-|z|^2}
 \prod_{i:c_i>0}(b+d c_i|u_i^*z|^2)\,dz.                                                             \tag{4}
\]
When \(b=0\) and some \(c_i=0\), the permanent is zero and cannot be maximal, as the block construction below gives a positive value.

Regard \(\mathbb C^r\) and \(\mathbb C\) as real Euclidean spaces. The maps \(B_i z=u_i^*z\) are coisometries and \(\sum_i c_iB_i^*B_i=I\). For \(c_i>0\) put
\[
 H_i(\xi)=e^{-|\xi|^2}(b+d c_i|\xi|^2)^{1/c_i}.
\]
The integrand in (4) is \(\prod_i H_i(B_i z)^{c_i}\). By the geometric Brascamp–Lieb inequality ([Ball's inequality, Bennett–Carbery–Christ–Tao, Proposition 2.8](https://arxiv.org/pdf/math/0505065#page=13)), the integral is at most \(\prod_i(\int_\mathbb C H_i)^{c_i}\). The powers of \(\pi\) cancel against \(\pi^r\). Consequently the log of (4), when positive, is at most
\[
 \sum_{i:c_i>0}g(c_i)+\sum_{i:c_i=0}\log b,\qquad g(c)=cF(1/c).                                         \tag{5}
\]

Here \(F\) is strictly concave on \(t>0\). For completeness, the function
\[
 \Phi(t,x)=\exp\!\left[t\log(b+d x/t)-x\right],\qquad x>0,
\]
is jointly log-concave by the perspective construction, with strict logarithmic inequality along two points if their \(x/t\) ratios differ. For \(t_1\ne t_2\), write \(I_i=\int_0^\infty\Phi(t_i,x)\,dx\) and \(p_i(x)=\Phi(t_i,x)/I_i\). Use the increasing quantile transport \(\tau\) from \(p_1\) to \(p_2\), so \(\tau'(x)=p_1(x)/p_2(\tau(x))\) and \(\tau(0+)=0\). At \(t_\theta=(1-\theta)t_1+\theta t_2\), change variables by \(x_\theta=(1-\theta)x+\theta\tau(x)\). The pointwise log-concavity and \((1-\theta)+\theta\tau'\geq(\tau')^\theta\) show
\[
 \int\Phi(t_\theta,x_\theta)\,dx_\theta
 \ \geq\ \int\Phi(t_1,x)^{1-\theta}\Phi(t_2,\tau(x))^\theta(\tau')^\theta\,dx
 \ =\ I_1^{1-\theta}I_2^\theta .
\]
If equality held for \(0<\theta<1\), the derivative inequality would imply \(\tau'=1\) everywhere and hence \(\tau(x)=x\), while the perspective equality requires \(x/t_1=\tau(x)/t_2\) for almost all \(x>0\). This is impossible.

For \(c_1,c_2>0\) distinct, the ratios \(1/c_1\) and \(1/c_2\) are distinct, so \(g(c)=cF(1/c)\) is strictly concave by the same perspective rule. If \(b>0\), set \(h(u)=\log(b+du)-u\) and extend \(g\) continuously at \(0\) by \(g(0)=\sup_{u\geq0}h(u)\geq\log b\). Indeed
\[
 F(t)=\log t + \log\int_0^\infty e^{t h(u)}\,du                                                       \tag{6}
\]
and the Laplace limit for \(F(t)/t\) follows by bounding the integral above by \(e^{(t-1)\sup h}\int e^h\) for \(t\geq 1\), and below by integrating over an interval of positive length where \(h\) is arbitrarily close to its supremum. Strict concavity persists including the endpoint: equality in an endpoint chord would force linearity on its interior. Thus (5) is at most \(\sum_i g(c_i)\leq n g(r/n)=rF(m)\), with strict inequality unless every \(c_i=r/n\). This also proves the bound when \(b=0\), since we already dealt with zero rows.

## 3. Equality forces orthogonal row directions

We use the heat-flow equality identity in the same geometric Brascamp–Lieb inequality, giving the argument for these functions. Suppose first that equality in the final upper bound holds, so all \(c_i=c=r/n>0\) and equality holds in Brascamp–Lieb. Let \(H_{i,t}\) solve the usual heat equation with initial data \(H_i\), and put
\[
 G_t(z)=\prod_i H_{i,t}(B_i z)^c,\quad
 w_{i,t}(\xi)=\nabla\log H_{i,t}(\xi),\quad I(t)=\int G_t .
\]
For positive \(t\), differentiating and integrating by parts gives
\[
 I'(t)=\int G_t(z)
 \left[\sum_i c\,|w_{i,t}(B_i z)|^2-
 \left|\sum_i c B_i^*w_{i,t}(B_i z)\right|^2\right]dz.                                                \tag{7}
\]
Indeed \(\partial_t\log H_{i,t}=\Delta\log H_{i,t}+|\nabla\log H_{i,t}|^2\). Coisometry identifies the sum of the pulled-back Laplacians with \(\Delta\log G_t\), whose integral against \(G_t\) is \(-\int G_t|\nabla\log G_t|^2\). The differentiation and boundary terms are justified by completing the square in the heat convolution: \(H_{i,t}(\xi)\) is a Gaussian \(e^{-|\xi|^2/(1+4t)}\) times a constant times the expectation of \((b+d c|\cdot|^2)^{1/c}\) under a Gaussian of mean \(\xi/(1+4t)\) and positive variance depending on \(t\). The expectation is comparable to \((1+|\xi|^2)^{1/c}\) for \(t\) in any compact subinterval of \((0,\infty)\), by the moment bound and restriction to a ball or annulus of positive probability. Its derivatives grow at most polynomially by differentiating the Gaussian kernel. The analogous upper Gaussian bound down to \(t=0\) gives \(I(t)\to I(0)\) by dominated convergence. The initial \(H_i\) is \(C^1\) with locally continuous first derivatives, and convergence of gradients follows by the usual heat approximate identity; logs are used only where \(H_i>0\).

The map \(z\mapsto(\sqrt{c}\,B_i z)_i\) is an isometry, so the bracket in (7) is the squared norm of the component of \((\sqrt{c}\,w_{i,t}(B_i z))_i\) perpendicular to its range. Its integral is nonnegative. Brascamp–Lieb gives the same upper bound for every \(t\) because heat preserves the integrals of \(H_{i,t}\). As equality holds initially, \(I(t)\) is constant. The bracket is zero everywhere for \(t>0\) by continuity and positivity. Taking \(t\downarrow0\) shows
\[
 w_i(B_i z)=\sum_j c B_iB_j^* w_j(B_j z),\qquad
 w_i(\xi)=-2\xi+\frac{2d\,\xi}{b+d c|\xi|^2},                                                        \tag{8}
\]
at all \(z\) for \(b>0\) and off the hyperplanes \(B_i z=0\) for \(b=0\). Real gradients have been identified with complex coordinates in this formula.

Group the \(u_j\)'s by their complex one-dimensional span \(E\), with a unit representative \(v_E\). The linear term in (8) cancels by the frame identity. In the remaining sum, the term from group \(E\) is a constant times
\[
 |E|\,\frac{(u_i^*v_E)(v_E^*z)}{b+d c|v_E^*z|^2},
\]
where \(|E|\) here counts rows in the group, and phases cancel. We show that \(u_i\) is orthogonal to every group not containing \(i\). If \(b>0\), choose \(z\) for which the finitely many \(|v_E^*z|^2\) are positive and pairwise distinct; the excluded real quadrics are proper. Evaluate (8) at \(\sqrt{x}\,z\) for \(x>0\) and divide by \(\sqrt{x}\). The resulting rational identity in \(x\) has a distinct possible pole at \(-b/(dc\,|v_E^*z|^2)\) for each group. The left side has no pole there for \(E\) not containing \(i\), so its sole right-hand residue vanishes, giving \(u_i^*v_E=0\). If \(b=0\), fix such an \(E\) and choose \(z_0\in v_E^\perp\) avoiding all the other hyperplanes; their intersections with \(v_E^\perp\) are proper. Let \(z=z_0+\varepsilon v_E\) for real \(\varepsilon\downarrow0\). Multiplying by \(\varepsilon\) before taking the limit kills all terms except that of \(E\), giving the same orthogonality. If there is only one group there is nothing to prove at this step.

The pairwise orthogonal group directions span \(\mathbb C^r\) by the frame identity, and each has total weight \(1\). Thus there are \(r\) groups each of size \(1/c=n/r\), proving divisibility and the displayed block form. Conversely, for any positive integer block size \(j\), the rank-one block \(bI_j+(d/j)J_j\) has permanent \(\mathbb E(b+dT/j)^j=e^{F(j)}\) by (4). Independent blocks give the product of these values. Equal blocks attain (2), since \(\mathbb E T^k=k!\). If a real matrix is in the equality family, within a block each phase ratio is real and hence is a sign, so signs suffice. The maximum is attained by compactness of the unitary or orthogonal orbit; hence the upper bound is strictly larger when \(r\nmid n\).

## 4. The uniform gap for nondivisible multiplicities

Taking \(r-s\) blocks of size \(q\) and \(s\) of size \(q+1\) proves the lower bound in (1). In (6) differentiation twice for \(t>0\) gives
\[
 F''(t)=-t^{-2}+\operatorname{Var}_t(h),\qquad
 d\mathbb P_t(u)=\frac{e^{th(u)}}{\int_0^\infty e^{th(v)}\,dv}\,du .
\]
The formula is valid when \(b=0\) also: the only endpoint singularity of \(h\) is logarithmic at \(u=0\), and \(h\) decays linearly at infinity up to a logarithm. In particular, \(-1/t^2\leq F''(t)\leq0\). If \(m_i=q\) or \(q+1\) are the sizes above, then \(\sum_i(m_i-m)=0\) and Taylor's theorem on \([q,q+1]\) yields
\[
 \sum_i F(m_i)\ \geq\ rF(m)-\frac{1}{2q^2}\sum_i(m_i-m)^2
 \ =\ rF(m)-\frac{r(s/r)(1-s/r)}{2q^2}.
\]
This is (3). In particular the two bounds remain uniform as either eigenvalue or their ratio varies. They need not identify the exact nondivisible optimizer.
