# Paired atom splitting disproves the Breuer–Last–Simon Nevai conjecture

Research draft, 18 December 2026. This proves failure of the actual weak kernel localization condition for the measure's own almost-everywhere quantifier, as well as failure of the associated polynomial-ratio conjecture.

Let \(\mu\) be a compactly supported probability measure of infinite support, \(p_j^\mu\) its orthonormal polynomials with positive leading coefficients, and
\[
 K_n^\mu(x,y)=\sum_{j=0}^n p_j^\mu(x)p_j^\mu(y),\qquad
 F_n^\mu(x)=\frac{|p_n^\mu(x)|^2}{K_n^\mu(x,x)},\qquad
 d\eta_{n,x}^\mu(y)=\frac{|K_n^\mu(x,y)|^2}{K_n^\mu(x,x)}\,d\mu(y).
\]
**Theorem.** There is a nonatomic Cantor probability measure on two fixed disjoint closed intervals \(I_A,I_B\subset(-1,1)\) such that at **every** point \(x\) of its support, \(\limsup_n F_n^\mu(x)\ge1/3\), and the limsup of the \(\eta_{n,x}^\mu\)-mass in the interval opposite \(x\) is at least \(1/6\). There is also a second such measure for which at every support point except possibly a countable set, \(\limsup_n F_n^\mu(x)=1\) and the limsup opposite-side mass is at least \(1/2\). Both supports can be chosen with Hausdorff dimension zero.

This directly disproves [Breuer–Last–Simon, *The Nevai Condition*, Conjecture 1.4](https://arxiv.org/pdf/0809.2255#page=5), proposed in 2008 (journal 2010): \(\eta_{n,x}^\mu\) does not converge weakly to \(\delta_x\), even for \(\mu\)-almost every \(x\). It also disproves the related ratio statement explicitly displayed by [Van Assche, Problem 1.6 in the 2008 open-problem session report](https://wis.kuleuven.be/analyse/members/walter/jatopen-problems.pdf#page=7). Breuer–Last–Simon Theorem 1.2 needs a positive lower bound on the Jacobi off-diagonals for the converse from weak localization to the ratio; no such equivalence is invoked here. A single split can give a large ratio while the squared kernel stays local. The construction uses two far-apart, simultaneously activated directions to prevent this.

## 1. Two synchronized splits force remote kernel mass

Let \(\nu\) have \(s\) distinct atoms in \(I_A\cup I_B\), and select one center \(x_A\) in \(I_A\) and one center \(x_B\) in \(I_B\), of respective positive masses \(m_A,m_B\). Put \(q(t)=\prod_{u\in\operatorname{supp}\nu}(t-u)\), and let \(D_i=q'(x_i)\ne0\) for \(i=A,B\). For fixed \(0<\theta<1\) and a small parameter \(t>0\), put
\[
 h_i=\frac{t}{\sqrt{m_i}\,|D_i|}.
\]
Replace each selected atom by masses \(\theta m_i\) at \(x_{i,L}=x_i-(1-\theta)h_i\) and \((1-\theta)m_i\) at \(x_{i,R}=x_i+\theta h_i\), leaving the other atoms unchanged. Call the new measure \(\nu_t\). Each split preserves its barycenter, and both contribute equally to the leading squared norm of \(q\).

The Gram matrix on polynomials of degree at most \(s-1\) is positive definite at \(\nu\) and remains uniformly invertible as \(t\downarrow0\). For \(0\le j<s\), \(\langle q,y^j\rangle_{\nu_t}=O(t^2)\) by first-order cancellation at each of the two barycenter-preserving splits. Thus the monic orthogonal polynomial of degree \(s\) for \(\nu_t\) is \(q-r_t\), where all coefficients of \(r_t\) are \(O(t^2)\). Its leading values at the children are respectively \(-(1-\theta)h_iD_i+O(t^2)\) and \(\theta h_iD_i+O(t^2)\). At unchanged atoms its values are \(O(t^2)\). Its squared norm is therefore
\[
 \sum_{i=A,B} m_i\theta(1-\theta)h_i^2D_i^2+O(t^3)
 =2\theta(1-\theta)t^2+O(t^3).
\tag{1}
\]
In the limit, \(p_s^{\nu_t}\) has squared values \((1-\theta)/(2m_i\theta)\) and \(\theta/[2m_i(1-\theta)]\) at the two children of \(i\), has vanishing values at unchanged atoms, and assigns exactly half its squared \(L^2\)-norm to each child pair.

The old polynomials through degree \(s-1\) converge coefficientwise to those of \(\nu\). By interpolation they are a complete orthonormal basis of functions on its \(s\) atoms. Thus \(K_{s-1}^\nu(x_i,x_i)=1/m_i\), and \(K_{s-1}^\nu(x_i,u)=0\) at every other old atom \(u\). Consequently the old kernel at a selected child and any atom in the opposite interval tends to zero, including when that opposite atom is also a newly split child. The finite sum of these cross terms has no other limiting contribution because all the normalized degree-\(s\) values here are bounded for the fixed old configuration and fixed \(\theta\).

Let \(\chi_i\) be a fixed continuous function on \([-1,1]\) equal to 1 on \(I_i\) and 0 on the other interval. At a child \(z\) in \(I_i\), \(K_s^{\nu_t}(z,z)\) tends to \(1/m_i\) plus the limiting squared \(p_s^{\nu_t}(z)\). On the opposite interval only the new term \(p_s^{\nu_t}(z)p_s^{\nu_t}(y)\) contributes to the limiting numerator, and the integral of its square there contributes asymptotically half the squared \(p_s^{\nu_t}(z)\). With \(i'\) denoting the other side, we obtain at either side's children the limits
\[
\begin{array}{c|cc}
 z & F_s^{\nu_t}(z)&\displaystyle\int\chi_{i'}\,d\eta_{s,z}^{\nu_t}\\ \hline
 x_{i,L} &(1-\theta)/(1+\theta)&(1-\theta)/(2(1+\theta))\\
 x_{i,R} &\theta/(2-\theta)&\theta/(2(2-\theta)).
\end{array}
\tag{2}
\]
All limits in (2) are as \(t\downarrow0\). The signs of \(D_A,D_B\) do not affect the conclusion.

## 2. Protecting all finite jumps through a Cantor limit

Start with one atom at the center of each of \(I_A,I_B\), both of mass \(1/2\), for example the two intervals \([-3/4,-1/4]\), \([1/4,3/4]\). Maintain disjoint closed centered intervals for the current atoms. Each atom on side \(A\) is indexed by a binary word; pair it with the corresponding word on side \(B\). Split one such pair at a time in breadth-first order, finite levels in succession, with both children lying inside their parent's interval and assigned disjoint closed centered subintervals. Write \(\nu^{(j-1)}\) for the measure just before the \(j\)-th pair split, whose atom count is \(s_j=2j\), and \(\nu^{(j)}\) for the measure after it. Let \(d\) be the depth of its two children on each side.

Pick any desired strict lower bounds below the relevant limits in (2). At this finite step take \(t\) sufficiently small to achieve the inequalities. At \(\nu^{(j)}\) the Gram matrix through degree \(s_j\) is positive definite. Both \(F_{s_j}^\lambda(z)\) and the displayed continuous-test integrals against \(\eta_{s_j,z}^\lambda\) depend continuously on the compactly supported probability \(\lambda\) and on \(z\) near this configuration. Indeed polynomial coefficients depend continuously on the moments, and the integral of the bounded continuous test times the squared polynomial is continuous; the denominator is nonzero. Thus there is \(\varepsilon_j>0\) such that the relevant inequalities persist whenever \(W_1(\lambda,\nu^{(j)})<\varepsilon_j\) and \(z\) lies within \(\varepsilon_j\) of the corresponding child center. Give children intervals of radius less than \(\varepsilon_j/2\) and diameter at most \(2^{-d^2}\). Here \(W_1\) is Wasserstein-1 distance on \([-1,1]\), metrizing weak convergence.

For each later split numbered \(k>j\), require that the greatest movement of either selected atom be less than \(2^{-(k-j+1)}\varepsilon_j\) for all previous \(j\), and less than \(2^{-k}\). These are finitely many positive upper bounds, possible because both displacements tend to zero as \(t\downarrow0\). The sum of these movement bounds controls the total future \(W_1\) change by coupling each splitting atom to its children. The measures converge to a probability \(\mu\) with \(W_1(\mu,\nu^{(j)})\le\varepsilon_j/2\) at every protected stage. Every \(\mu\)-support point in a protected child interval therefore retains the chosen ratio and kernel bounds for degree \(s_j\). On the final support the test \(\chi_{i'}\) is exactly the indicator of the opposite interval, so this is actual opposite-side mass.

On either side, disjoint nested closed intervals of shrinking diameters give one distinct point per infinite binary path. The limit measure is the pushforward of the cylinder masses prescribed by the splitting weights: each cylinder's initial descendant mass remains within its fixed interval throughout subsequent stages. Every cylinder has positive mass, so the whole Cantor set is the support. At depth \(d\) there are \(2\cdot2^d\) intervals of diameter at most \(2^{-d^2}\), proving Hausdorff dimension zero. A bound tending to zero on the largest level mass proves nonatomicity.

## 3. Two choices of weights

*Uniform support.* Use \(\theta=1/2\) at every split, preserving bounds \(1/3-\epsilon_d\) for the ratio and \(1/6-\epsilon_d\) for opposite-interval mass on all children, with \(\epsilon_d=2^{-d-4}\). The maximum level mass is \(2^{-d-1}\). Every support path encounters its own child at every depth at increasing indices \(s_j\), giving both claimed limsups. Since \(\chi_{i'}(x)=0\) at a point in \(I_i\), the remote mass disproves weak localization.

*Sharp ratio on almost all points.* At level \(d\) take \(\theta_d=1/(d+2)\). Preserve the left-child values of (2) up to an error of \(\epsilon_d=2^{-d-4}\) on both sides; no condition is needed on right children. The maximal level mass is at most \(\tfrac12\prod_{l=1}^d(1-\theta_l)=1/(d+2)\to0\). Paths with infinitely many left choices have limsup ratio 1 and limsup remote mass at least \(1/2\), since the two left limits in (2) tend to those values. The paths with only finitely many left choices form a countable set on either side, hence a \(\mu\)-null set.

## 4. Prior scope

The examples in Breuer–Last–Simon §§3–5 establish failure on sets measured by Lebesgue measure (or logarithmic capacity), not by the corresponding orthogonality measure. The present failures have no implication against modern bulk universality on the absolutely continuous part (see [Eichinger–Lukić–Simanek, Annals of Mathematics 203 (2026), 471–510](https://annals.math.princeton.edu/2026/203-2/p02), and the implication from pointwise universality in [Breuer–Duits](https://math.huji.ac.il/~jbreuer/BreuerDuitsOPE.pdf)). Exact-keyword searches in the two project repositories and in the primary literature for Conjecture 1.4, singular continuous counterexamples, Cantor supports, and atom splitting found no earlier construction of this type. This is not an exhaustive priority claim.
