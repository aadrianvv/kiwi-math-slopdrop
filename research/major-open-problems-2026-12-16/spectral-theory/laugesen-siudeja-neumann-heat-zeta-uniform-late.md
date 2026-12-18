# The ball minimizes Neumann heat trace at a uniform late time

## 1. Exact scope and antecedents

Let $d\geq2$, let $B$ be the unit ball of volume $V_d$, and let $B_\Omega$ denote a ball of the same volume as a connected bounded Lipschitz domain $\Omega\subset\mathbb R^d$. Write $0=\mu_0(\Omega)<\mu_1(\Omega)\leq\mu_2(\Omega)\leq\cdots$, with multiplicities, for its Neumann spectrum. Define
\[
 R_\Omega(t)=\sum_{i\geq1}e^{-t\mu_i(\Omega)},\qquad Z_\Omega(s)=\sum_{i\geq1}\mu_i(\Omega)^{-s}.
\]
There exist finite constants $T_d>0$ and $S_d>d/2$ such that
\[
 \begin{split}
 R_\Omega(t)&\geq R_{B_\Omega}(t)\quad
       \bigl(t\geq T_d(|\Omega|/V_d)^{2/d}\bigr),\\
 Z_\Omega(s)&\geq Z_{B_\Omega}(s)\quad(s\geq S_d).
 \end{split} \tag{1}
\]
Equality in either inequality occurs exactly for a ball, up to translation. Adding the common zero-mode term $1$ gives the heat-trace comparison.

[Laugesen–Siudeja, J. Spectr. Theory 4 (2014), p. 315](https://ems.press/content/serial-article-files/33516#page=7) ask whether the Neumann heat trace is always minimized by the equal-area disk. They note the large-time comparison suggested by Szegő–Weinberger; for a **fixed** nondisk, its strict first-eigenvalue gap does give eventual comparison, but neither that argument nor their Theorem 3.3 with its extra geometric normalization gives a time uniform over domains that can approach a disk. [Laugesen, Spectral Clouds 2020, final slide, question 3](https://nms.kcl.ac.uk/jean.lagace/SpectralClouds/2020/October5/SlidesLaugesen.pdf#page=13) asks the corresponding positive Neumann-zeta question for all $s>d/2$. This result covers only the indicated uniform late ranges of the two questions.

The first trial space and the radial energy density below are from [Weinberger, J. Rational Mech. Anal. 5 (1956), 633–636](https://doi.org/10.1512/IUMJ.1956.5.55021). The sharp first-$d$ reciprocal-sum comparison and its stability are already known from [He–Li–Tang, arXiv:2606.08271v2](https://arxiv.org/html/2606.08271v2) and [Li–Wang, arXiv:2607.19008](https://arxiv.org/abs/2607.19008). Only a local compression estimate is needed here. The additional issue is to control the entire higher spectrum uniformly as the domain approaches equality. [Frank–Larson, arXiv:2601.07341, Theorems 1.1–1.2](https://arxiv.org/html/2601.07341v1#S1.SS1) give the Lipschitz small-time expansion and a uniform convex-domain remainder in terms of inradius and surface area, not this exact fixed-volume comparison.

## 2. Balancing and a strict low-mode gain

Scale so $|\Omega|=|B|=V_d$. Put $\lambda_i=\mu_i(B)$; in particular $\lambda_1=\cdots=\lambda_d=\mu$ and $\lambda_{d+1}=\nu>\mu$. The first ball eigenspace has the orthonormal real basis $v_i(r\theta)=g(r)\theta_i$, $1\leq i\leq d$, with the positive increasing radial factor $g$ on $(0,1)$ and $g'(1)=0$. These are the standard first Neumann modes of the ball. For $r\geq1$, extend $g$ by $g(1)$. Choose the origin so that $\int_\Omega v_i=0$ for all $i$. Indeed, the continuous field
\[
 z\longmapsto\int_\Omega g(|x-z|)\frac{x-z}{|x-z|}\,dx
\]
(with the integrand zero at $x=z$) points strictly inward on the boundary of any sufficiently large centered ball. A continuous inward-pointing field has a zero, by Brouwer's theorem (if it were nonzero, its normalized direction times the radius would give a fixed point on that boundary pointing out).

At this center set
\[
 D=\int_{\Omega\triangle B}\min\bigl\{\bigl||x|-1\bigr|,1\bigr\}\,dx,\qquad
 \delta=|\Omega\triangle B|.
\]
The spherical tube estimate $|\{x:\bigl||x|-1\bigr|<a\}|\le C_d a$ for $0<a\le1/2$ gives $\delta^2\le C'_d D$: choose $a=c_d\delta\le1/2$ with $C_da\le\delta/2$ and integrate off this tube. We will also use the elementary rule that for a bounded radial profile $u$ Lipschitz close to radius $1$,
\[
 \left|\int_\Omega u(|x|)\,dx-\int_B u(|x|)\,dx\right|
 \le C(u)D . \tag{2}
\]
Subtract $u(1)$ from the integrands, using equality of volumes, and bound the difference pointwise by $C(u)\min\{|r-1|,1\}$. The same argument applies to a bounded matrix profile with a direction-independent value at radius $1$ and a uniform radial Lipschitz bound there.

Let $I+b$ be the mass matrix $\bigl(\int_\Omega v_i v_j\bigr)$ and $\mu I+e$ the stiffness matrix $\bigl(\int_\Omega \nabla v_i\cdot\nabla v_j\bigr)$. These are the unperturbed matrices plus $b,e$ with norms $O_d(\delta)$, since the extended profiles and gradients are bounded. The pointwise identity on $r=1$,
\[
 v v^\top+\bigl(\nabla v_i\cdot\nabla v_j\bigr)_{i,j}=g(1)^2I,
\]
follows from $g'(1)=0$: the terms are $g(1)^2\theta\theta^\top$ and $g(1)^2(I-\theta\theta^\top)$. Both entries are radially Lipschitz near $1$ (piecewise smooth with matching first derivatives of $v$), so (2) implies $b+e=O_d(D)$ in matrix norm.

Furthermore,
\[
 \operatorname{tr} b\geq0,\qquad \operatorname{tr}e\leq-c_d D. \tag{3}
\]
The first follows by comparing the increasing profile $g^2$ with $g(1)^2$ on the equal-volume inside and outside differences. The gradient trace is $E(r)=g'(r)^2+(d-1)g(r)^2/r^2$. The radial eigenfunction equation gives, for $0<r<1$,
\[
 E'(r)=-2\mu g(r)g'(r)
      -\frac{2(d-1)}r\left(g'(r)-\frac{g(r)}r\right)^2\le0 .
\]
Outside, $E(r)=(d-1)g(1)^2/r^2$; its derivative at $1$ from either side is $-2(d-1)g(1)^2<0$. Thus $E(r)-E(1)$ has the sign of $1-r$, and magnitude at least $c_d\min\{|r-1|,1\}$ everywhere, by strict slope near $1$ and monotonicity away from $1$. This proves the second inequality in (3).

In particular, for every size of deformation,
\[
 \mu_1(\Omega)\leq \frac{\operatorname{tr}(\mu I+e)}
                             {\operatorname{tr}(I+b)}
 \leq \mu-c_0 D, \tag{4}
\]
where one can take $c_0=c_d/d$. The first inequality sums the Rayleigh inequalities for the mean-zero $v_i$; the numerator is nonnegative and the denominator is at least $d$.

Let $\mathcal H_\Omega=H^1(\Omega)/\mathbb R$ have the energy inner product. Poincaré's inequality and Rellich compactness give a compact nonnegative operator $A_\Omega$ determined by
\[
 \langle A_\Omega u,w\rangle_E=
 \operatorname{Cov}_\Omega(u,w):=
 \int_\Omega uw-\frac1{V_d}\int_\Omega u\int_\Omega w.
\]
Its nonzero eigenvalues, including their multiplicities, are $\mu_i(\Omega)^{-1}$, by the Neumann weak eigenfunction equation. When $D>0$ is sufficiently small, $\mu I+e$ is positive definite. For any energy-orthonormal basis $(q_i)_{1\leq i\leq d}$ of the trial space spanned by $v_i$ modulo constants, put $a_i=\langle A_\Omega q_i,q_i\rangle_E$. Then
\[
 \begin{split}
 \sum_{i=1}^d a_i
  &=\operatorname{tr}\bigl[(\mu I+e)^{-1}(I+b)\bigr]\\
  &\geq \frac d\mu+\frac{\operatorname{tr}b}{\mu}
                 -\frac{\operatorname{tr}e}{\mu^2}
                 -\frac{\operatorname{tr}(eb)}{\mu^2}
   \ \geq\ \frac d\mu+c_1D . 
 \end{split} \tag{5}
\]
The first inequality uses the scalar tangent bound $(\mu+x)^{-1}\geq\mu^{-1}-\mu^{-2}x$ on $x>-\mu$, applied to $e$, and positivity of $I+b$. The last uses (3) and $-\operatorname{tr}(eb)=\operatorname{tr}(e^2)-\operatorname{tr}(e(e+b))\geq-O_d(\delta D)$. In particular, the trace gain is of order $D$, even if the individual trial eigenvalues split at order $\delta$.

## 3. Higher modes with polynomially bounded errors

Take a real $L^2(B)$-orthonormal ball eigenbasis $(\phi_i)$, omitting the constant and beginning with the $v_i$. In the separation of variables into radial Neumann functions and spherical harmonics, keep each full group having one common radial factor and angular degree consecutive, ordering groups by their common eigenvalue. Accidental equal eigenvalues between different groups cause no problem. Extend each $\phi_i$ radially constantly outside $B$. Its first derivatives match at the boundary because its Neumann derivative vanishes. Define energy trial vectors $w_i=\widetilde\phi_i/\sqrt{\lambda_i}$ modulo constants, and $\alpha_i=\lambda_i^{-1}$. Standard smooth elliptic estimates on the fixed ball give $\|\phi_i\|_{C^2(\overline B)}\le C_d(1+\lambda_i)^M$ for some $M=M(d)$ (iterate Sobolev Neumann regularity and embed). Outside $B$, sup norms and radial derivatives of value and gradient profiles are controlled by that bound: the gradient is purely tangential and has factor $1/r$. In particular, values and gradients are globally bounded with such polynomial dependence, and the squares of each have polynomially bounded radial Lipschitz constant close to radius $1$.

For the first $i$ trial vectors, denote their energy and covariance matrices by $I+\mathcal E$ and $\operatorname{diag}(\alpha_j)_{j\le i}+\mathcal F$, respectively. There is a fixed increasing polynomial bound $P$ in $1+\lambda_i$ with
\[
  \|\mathcal E\|+\|\mathcal F\|\le \delta\,P(1+\lambda_i). \tag{6}
\]
Indeed, the unperturbed orthogonality in energy and the $L^2$ diagonal form hold on $B$. Each entry changes by $O_d(\delta)$ times a polynomial in $1+\lambda_i$, with the covariance mean-product correction actually $O_d(\delta^2)$ times a polynomial since the means on $B$ are zero. The matrix size $i$ is at most $C_d(1+\lambda_i)^{d/2}$ by the counting bound on the fixed ball and can be absorbed into the polynomial.

Take an eigenvalue cutoff $L\ge\nu$ for which the right side of (6) is at most $1/4$ on each prefix (in particular, at $L$), and perform energy Gram–Schmidt in order for all $\lambda_i\le L$. With $a_i=\langle A_\Omega q_i,q_i\rangle_E$ for the resulting normalized vectors, the expansion for a single $i$ is
\[
 a_i=\alpha_i+\mathcal F_{ii}-\alpha_i\mathcal E_{ii}
                    +O_d\bigl(\delta^2 P_1(1+\lambda_i)\bigr). \tag{7}
\]
The expansion uses only the first $i$ vectors, so its polynomial $P_1$ does not depend on $L$. In detail the projection of $w_i$ onto the span of the earlier $w_j$ has coefficient vector $(I+\mathcal E_{<i,<i})^{-1}\mathcal E_{<i,i}$, of Euclidean norm at most $2\delta P(1+\lambda_i)$. Thus the residual has squared energy norm $1+\mathcal E_{ii}+O_d(\delta^2P^2)$, bounded away from zero by the uniform lower bound on the energy matrix. Its covariance is $\alpha_i+\mathcal F_{ii}+O_d(\delta^2P^2)$: the earlier off-diagonal covariance entries in column $i$ come only from $\mathcal F$, and the earlier covariance submatrix is bounded in norm by $\mu^{-1}+1/4$. Dividing gives (7) for an enlarged fixed polynomial $P_1$.

For each complete angular group $\mathcal G$ with common $\lambda$, both $\sum_{i\in\mathcal G}w_i(x)^2$ and $\sum_{i\in\mathcal G}|\nabla w_i(x)|^2$ are radial, using the indicated extended representatives. Rotations act by orthogonal mixing on the group; the value and gradient squared sums are independent of the choice of orthonormal angular basis and rotations preserve gradient norm. By (2), the sum over $\mathcal G$ of the linear terms in (7) is $O_d(D|\mathcal G|)$ times a polynomial in $1+\lambda$; the mean-product correction and (7)'s remainder meet the same bound by $\delta^2\lesssim_d D$. We have proved, for a fixed increasing polynomial $P_2$ and every complete group above the first,
\[
 \sum_{i\in\mathcal G}(a_i-\alpha_i)
       \ge -D\,|\mathcal G|P_2(1+\lambda). \tag{8}
\]
The cancellation in (8) would not be valid for an arbitrarily truncated angular group. The cutoff $\lambda_i\le L$ includes every member at the cutoff eigenvalue, and the first group of size $d$ is treated by (5).

## 4. Uniform cutoffs and completion

Write $h=h_t(x)=e^{-t/x}$ for heat ($h_t(0)=0$), and $h=h_s(x)=x^s$ for the zeta sum. They are nonnegative and increasing. The zeta function here uses $s>1$, so $h_s$ is convex on $[0,\infty)$. For heat, $h_t''(x)=t e^{-t/x}x^{-3}(t/x-2)$, hence convexity on $[0,t/2]$. In the heat case, assume $t/2\ge\mu^{-1}$, and first dispose of $\|A_\Omega\|>t/2$: the first positive term alone is then $>e^{-2}$, whereas $R_B(t)<e^{-2}$ for all sufficiently large $t$, independently of $\Omega$. Otherwise all tested numbers, the spectrum of $A_\Omega$, and the ball reference points lie in the convexity interval.

For either $h$, scalar Jensen in the spectral measure of each energy-unit $q_i$, then the trace bound for a finite orthonormal family, gives $\operatorname{Tr}h(A_\Omega)\ge\sum_{\lambda_i\le L}h(a_i)$. This remains true when the left side is infinite. Apply the tangent at $\alpha_i$ to each summand: (5) gives a gain $c_1D h'(\mu^{-1})$ from the first $d$, and (8), using a common tangent slope in each complete group, bounds the total higher-mode loss by $D\sum_{i>d}h'(\alpha_i)P_2(1+\lambda_i)$. Thus for every admissible $L$,
\[
 \operatorname{Tr}h(A_\Omega)-\sum_{i\ge1}h(\alpha_i)
 \ge c_1D h'(\mu^{-1})
     -D\sum_{i>d}h'(\alpha_i)P_2(1+\lambda_i)
     -\sum_{\lambda_i>L}h(\alpha_i). \tag{9}
\]
The higher-mode slope sum divided by $h'(\mu^{-1})$ tends to zero uniformly on $t\ge T_0$ as $T_0\to\infty$, or on $s\ge S_0$ as $S_0\to\infty$, respectively. The ratios are $(\lambda_i/\mu)^2 e^{-t(\lambda_i-\mu)}$ and $(\lambda_i/\mu)^{1-s}$. Use the strict gap $\nu>\mu$ and polynomial counting to dominate the summable tails at fixed sufficiently large $T_0,S_0$. Choose these thresholds so the second term of (9) costs at most $c_1D h'(\mu^{-1})/4$.

For heat take $L=K\log(1/D)$ with $K>4/T_0$. Uniformly for $t\ge T_0$,
\[
 \frac{\sum_{\lambda_i>L}h_t(\alpha_i)}{h_t'(\mu^{-1})}
   =\frac1{t\mu^2}\sum_{\lambda_i>L}e^{-t(\lambda_i-\mu)}
   \le C_d(T_0)e^{-(T_0/2)(L-\mu)}=o(D).
\]
For zeta choose $\gamma>0$ sufficiently small that $D^{1/2} P(1+D^{-\gamma})\to0$ and put $L=D^{-\gamma}$. Increase $S_0$ so $\gamma(S_0-d/2)>1$. For $L>\mu$, the counting bound gives uniformly for $s\ge S_0$
\[
 \frac{\sum_{\lambda_i>L}h_s(\alpha_i)}{h_s'(\mu^{-1})}
  =\frac1{s\mu}\sum_{\lambda_i>L}\left(\frac{\mu}{\lambda_i}\right)^s
  \le C_d(S_0)L^{d/2-S_0}=o(D).
\]
In both cases $L\ge\nu$ and (6) gives the required uniform prefix bound for all sufficiently small $D$: use $\delta\lesssim_d D^{1/2}$. Pick a single $D_0>0$ so both cutoffs work and both last terms in (9) cost at most $c_1D h'(\mu^{-1})/4$ for $0<D<D_0$. This proves strict comparison in that case, including domains with eigenvalue crossings and those with no smooth boundary perturbation description.

If $D\ge D_0$, (4) implies $\mu_1(\Omega)\le\mu-\eta$ for a fixed $0<\eta<\mu$. Uniformly in these domains the first positive term by itself dominates the full ball sum at sufficiently large $t$ or $s$, since
\[
 \sum_{i\ge1}e^{-t\lambda_i}=e^{-t\mu}(d+o(1)),\qquad
 \sum_{i\ge1}\lambda_i^{-s}=\mu^{-s}(d+o(1)).
\]
Indeed, its lower bound divided by the corresponding first ball term is at least $e^{t\eta}$ or $(\mu/(\mu-\eta))^s$. The thresholds can be increased after $D_0$ is chosen, because all the previous estimates hold throughout their respective infinite ranges. Finally, $D=0$ implies the domains agree up to a null set, hence exactly: any point of one open domain not in the other would have a whole missing ball or a positive-measure exterior portion near a Lipschitz boundary point. Scaling the eigenvalues gives (1).
