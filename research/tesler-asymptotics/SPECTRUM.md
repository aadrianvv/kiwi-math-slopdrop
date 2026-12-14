# The spectrum and sharp growth constant of the Chan–Robbins–Yuen transfer matrix

Research draft. Proposed proof, pending external review.

## 1. Results

For a partition $\pi=(x_1,\ldots,x_\ell)$ of $t$, let $M_t(\pi,\sigma)$ count the choices $0\le y_j\le x_j$ of integers for which
$$
 x_1-y_1,\ldots,x_\ell-y_\ell,\ \sum_j y_j
$$
after deleting zeroes and sorting give $\sigma$. Equal parts still occupy distinct positions. This is the transfer matrix of [Chan–Robbins–Yuen, §2](https://arxiv.org/pdf/math/9810154#page=3) (CRY); their final $y_{\ell+1}$ equals $t-\sum_j y_j$. Write $\rho_t$ for the spectral radius and $\mathcal P(q)=\prod_{m\ge1}(1-q^m)^{-1}$.

**Theorem.** All roots of the characteristic polynomial of $M_t$ are positive real numbers, in fact strictly larger than one for $t\ge1$. We have
$$
 \sum_{t\ge0} q^t\operatorname{tr}M_t=\mathcal P(q)^2,\qquad
 \boxed{\displaystyle
 \rho_t\sim C\,\frac{\pi}{\sqrt2\,6^{3/4}}\,
 t^{-3/4}\exp(\pi\sqrt{2t/3})},                                \tag{1}
$$
where $1/4\le C\le 1/e$. The constant has the following variational description independent of the finite matrices.

Take a Poisson point process on $[\delta,\infty)$, $\delta>0$, with intensity
$$
 \nu(dx)=\frac{e^{-x}}{x(1-e^{-x})^2}\,dx.
$$
Independently keep a point $x$ with probability $e^{-x}$, and add an independent process of intensity $(1-e^{-x})\nu(dx)$. Let $K_\delta$ be this transition operator in stationary $L^2$, and let $Y$ be the sum of point locations. For $w>0$ put
$$
 c_\delta(w)=\sup_{I:\,|I|=w}\|1_{\{Y\in I\}}K_\delta 1_{\{Y\in I\}}\|,
 \qquad c(w)=\inf_{\delta>0}c_\delta(w),\qquad
 C=\lim_{w\downarrow0} c(w)/w,                                 \tag{2}
$$
using open intervals and operator norms. We prove the limit exists; no closed form for $C$ is asserted.

The CRY observation of positive real roots was numerical; [Lewis–Morales, §4.3](https://arxiv.org/pdf/2612.15223#page=16) extend the tests through $t=25$. We make **no** irreducibility or simplicity claim. The leading logarithmic rate is already implicit in [Balashov–Bulavenko–Molybog, Theorem A](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i2p25/pdf/#page=2) for flat profiles with width much larger than $\sqrt t$; one can let the width grow sufficiently fast for each $t$. The refinement here is the polynomial factor and limiting constant for the growth base, as well as the all-order spectral positivity. This is not Ehrhart coefficient positivity.

## 2. The Hall operator

Use the Hall inner product on symmetric functions, in which the power-sum products $p^a=\prod_m p_m^{a_m}$ have squared norms $z_a=\prod_m m^{a_m}a_m!$ and are orthogonal. Write $h_j$ for the complete homogeneous symmetric functions, $h_0=1$, and $h_j^\perp$ for the adjoint of multiplication by $h_j$. On degree $t$ put
$$
 T_t=\sum_{j=0}^t h_j h_j^\perp.
$$
Indeed $\sum_j u^j h_j^\perp$ translates each $p_m$ by $u^m$, by taking adjoints in $\sum h_j u^j=\exp(\sum p_m u^m/m)$. Thus it adds the single letter $u$ to the alphabet. Applied to $h_\pi=\prod h_{x_i}$ it gives $\prod_i\sum_{y_i=0}^{x_i}u^{y_i}h_{x_i-y_i}$. Hence the matrix of $T_t$ in this basis is $M_t^\mathsf{T}$. This proves positive definiteness. For $t>0$, $\sum_{j\ge1}h_j h_j^\perp$ on degree $t$ has trivial kernel since the images of multiplication by the various $h_j$, $j\ge1$, span that degree.

For the CRY count $e(P_n,t)$, equivalently the integral flow count on the complete ordered graph on $n+1$ vertices with net flow $(t,0,\ldots,0,-t)$, the CRY recurrence gives
$$
 e(P_n,t)=\langle h_t,T_t^{\,n-1}h_t\rangle,\qquad
 \rho_t^{\,n-1}/t!\ \le e(P_n,t)\le \rho_t^{\,n-1}\quad(n\ge1).
$$
Here $\langle h_t,h_\pi\rangle=1$ by specialization to one letter of value one. In the orthonormal basis $p^a/\sqrt{z_a}$ the operator has nonnegative entries and $h_t$ has coordinates $1/\sqrt{z_a}\ge1/\sqrt{t!}$ (the $z_a$ are centralizer sizes). Take a nonnegative unit eigenvector at the top eigenvalue and use positivity of the other eigenvalues. In particular $\rho_t$ is exactly the exponential growth base as $n\to\infty$ for fixed $t$.

## 3. A stationary representation

For $\beta>0$ put $q=e^{-\beta}$, $s_m=q^m$ and
$$
 \lambda_m=\frac{s_m}{m(1-s_m)^2},\qquad
 \eta_m=(1-s_m)\lambda_m.
$$
On sequences $a=(a_m)$ of finite support use the product probability law $\pi$ of independent $\mathrm{Pois}(\lambda_m)$ counts. The sum of the means is finite. Define $K$ on $L^2(\pi)$ by retaining each unit at $m$ independently with probability $s_m$ and adding independent $\mathrm{Pois}(\eta_m)$ counts. A stationary pair is $(A+B,A+B')$ with mutually independent Poisson vectors of mean vectors $(s_m\lambda_m),(\eta_m),(\eta_m)$ respectively. Consequently $K$ is a positive semidefinite self-adjoint contraction, also true for any subset of sites and for (2).

Write $E(a)=\sum m a_m$ and $P_t$ for the projection onto $E=t$. Then
$$
 \|P_t K P_t\| = \frac{q^t}{\mathcal P(q)}\,\rho_t.              \tag{3}
$$
To see this, in the orthonormal point basis the kernel entry is the joint probability divided by the square root of the two marginal probabilities. At one site, suppressing subscripts, it is
$$
 e^{-\eta}\sqrt{a!b!}
 \sum_{h=0}^{\min(a,b)}
 \frac{s^h(\sqrt{s/m})^{a+b-2h}}{h!(a-h)!(b-h)!}.
$$
On multiplying over sites with both energies $t$, the exponential factors give $1/\mathcal P(q)$ by summing $\eta_m$, and the powers of $s$ give $q^t$. What remains is the matrix of $T_t$ in the orthonormal power-sum basis: it is the Gram matrix of translation $p_m\mapsto p_m+1$ on that degree, since the outputs $h_j^\perp f$ have distinct degrees. This proves (3).

For later use identify each site's point basis with $z^j/\sqrt{j!}$ in the Bargmann space of entire functions with squared norm $\pi_{\rm circ}^{-1}\int_{\mathbb C}|f(z)|^2 e^{-|z|^2}d^2z$, where $\pi_{\rm circ}$ denotes the circle constant. Put
$$
 \Gamma_b f(z)=f(bz),\qquad W_c f(z)=e^{cz-|c|^2/2}f(z-\bar c).
$$
For $|b|\le1$, $\Gamma_b$ has norm one; $W_c$ is unitary by translation, with adjoint $W_{-c}$. The one-site matrix above is $W_{\sqrt\lambda}\Gamma_s W_{\sqrt\lambda}^*$, immediately by expanding the exponential. Its trace is $(1-s)^{-1}$. Thus $\operatorname{tr}K=\mathcal P(q)$: sum the nonnegative diagonal entries first over configurations supported on the first $N$ sites, giving $\prod_{m\le N}(1-s_m)^{-1}\exp(-\sum_{m>N}\eta_m)$, and let $N$ grow. Taking traces in the matrix identity proving (3) gives the trace formula in (1), including $M_0=(1)$.

## 4. From individual energies to windows

Let $D_j=K^{1/2}P_jK^{1/2}$, so $\|D_j\|=\|P_j K P_j\|$. Uniformly for small $\beta$ and $j,l\ge0$,
$$
 \|D_j\|\ll\beta,\qquad \|D_j-D_l\|\ll \beta^2 |j-l|.           \tag{4}
$$
These are Fourier coefficient bounds. With $U_\theta$ multiplication by $e^{i\theta E}$ we have
$$
 \left\|K^{1/2}U_\theta K^{1/2}\right\|
 \le \exp\left(-\sum_m\frac{s_m(1-\cos m\theta)}{m(1-s_m^2)}\right)
 \ll e^{-c|\theta|/\beta}\qquad(|\theta|\le\pi).                    \tag{5}
$$
For the first inequality use the one-site formula. Up to unitaries and phase, the factor at $m$ is $\Gamma_r W_d\Gamma_r$ with $r=\sqrt{s_m}$ and $d=\sqrt{\lambda_m}(e^{im\theta}-1)$, by conjugating the rotation by the translation. Direct substitution gives
$$
 \Gamma_r W_d\Gamma_r
 =\exp\left(-\frac{(1-r^2)|d|^2}{2(1+r^2)}\right)
 W_{rd/(1+r^2)}\Gamma_{r^2} W_{rd/(1+r^2)}.
$$
Factor off any finite initial set of sites and bound the tail by one before passing to the limit. For $\beta\le|\theta|\le1$ use $m\le1/|\theta|$ and $1-\cos(m\theta)\gg m^2\theta^2$; for larger angles use $m=1$. Smaller angles only require the trivial bound. Fourier inversion, tested on pairs of unit vectors, gives (4) using $|e^{ij\theta}-e^{il\theta}|\le |j-l||\theta|$.

In particular for a fixed width $w>0$ and an interval $I$ of this width centered at $\beta t$, with $t\asymp\beta^{-2}$,
$$
 \frac{\|D_t\|}{\beta}
 =\frac{\|1_{\{\beta E\in I\}} K 1_{\{\beta E\in I\}}\|}{w}+O(w)+o(1).
                                                                    \tag{6}
$$
Indeed the numerator on the right is the norm of the sum of the $D_j$ with $\beta j\in I$, numbering $w/\beta+O(1)$. Use (4) after averaging. The constant in $O(w)$ is absolute.

## 5. Low sites can absorb the offset

From now on choose
$$
 \beta=\pi/\sqrt{6t},\qquad \sigma_\beta=\beta^{-1}\sqrt{\log(1/\beta)}.
$$
For fixed $0<\delta<1$ separate low sites $\beta m<\delta$ and high sites $\beta m\ge\delta$, writing $K=K_L\otimes K_H$ and $E=E_L+E_H$.

We record an elementary lattice local limit. For the energy $Z$ under the stationary law or the shared vector $A$ of §3, using either all sites or only low sites,
$$
 \sup_{j\in\mathbb Z}\left|
 \sigma_\beta \Pr(Z=j)-
 (2\pi)^{-1/2}\exp\left(-\frac{(j-\mathbb E Z)^2}{2\sigma_\beta^2}\right)
 \right|\longrightarrow0.                                        \tag{7}
$$
For Poisson means $b_m=\lambda_m$ or $s_m\lambda_m$ on these sites, $\sum m^2 b_m\sim\sigma_\beta^2$ and $\sum m^3 b_m=O(\beta^{-3})$: at $\beta m\le1$ use $b_m=(1+O(\beta m))/(\beta^2m^3)$, and the tail decays exponentially in $\beta m$ with prefactor $O(1/m)$. Hence the centered characteristic function at $u/\sigma_\beta$ tends to $e^{-u^2/2}$ by Taylor expansion. Its modulus at angle $\theta$ is $\exp(-\sum b_m(1-\cos m\theta))$. For $|\theta|\le\sqrt\beta$, sites $m\le1/\sqrt\beta$ give a bound $e^{-c\sigma_\beta^2\theta^2}$; for $\sqrt\beta<|\theta|\le\pi$, site one gives $e^{-c/\beta}$. Rescaled Fourier inversion now proves (7) uniformly.

The full stationary mean energy is
$$
 \sum_m m\lambda_m=\sum_m\frac{m}{e^{\beta m}-1}
 =\frac{\pi^2}{6\beta^2}+O(\beta^{-1})=t+O(\beta^{-1}),
$$
by expanding in geometric series and comparing the decreasing function $x/(e^x-1)$ to its integral. Removing high sites changes this by $O_\delta(\beta^{-1})$.

Fix $\varepsilon>0$ and a real $h$. Let $J$ be the interval of width $\varepsilon$ centered at $\beta t-h$. The low-site indicator $f=1_{\{\beta E_L\in J\}}$ satisfies
$$
 \frac{\langle f,K_L f\rangle}{\|f\|^2}
 \ge 1-O(\sqrt\delta/\varepsilon)-o(1).                           \tag{8}
$$
In fact (7) gives $\|f\|^2\sim\varepsilon/(\sqrt{2\pi}\beta\sigma_\beta)$ for fixed $\delta,\varepsilon,h$. In a stationary pair condition on the low immigrant energies $B_L,B_L'$ (here indicating the energies of $B,B'$). For the first event to hold but not the second, the shared energy has at most $|B_L-B_L'|+1$ possible values. Each costs $O(1/\sigma_\beta)$ by (7), and $\beta^2\operatorname{Var}(B_L)=\beta^2\sum_{\beta m<\delta}m^2\eta_m\le\delta$. This proves (8) with an absolute constant in the displayed $O$-term.

## 6. The continuum high-site window

Denote by $b_\beta(I)$ the norm of the compression of $K_H$ to $\beta E_H\in I$. For fixed $\delta$ and $0<\varepsilon<w$,
$$
 \limsup_{\beta\to0}\sup_{|I|=w-\varepsilon} b_\beta(I)\le c_\delta(w),
 \qquad
 \liminf_{\beta\to0} b_\beta(I)\ge
 \|1_{\{Y\in I\}}K_\delta1_{\{Y\in I\}}\|\quad(I\text{ fixed open}).       \tag{9}
$$

Here are details to handle the varying Hilbert spaces. In the high discrete model each site $x_m=\beta m$ has intensity $\lambda_m=\beta\,d\nu/dx(x_m)$. Partition $[\delta,\infty)$ into bins of length $\beta$ starting at $\delta$, assigned successively to these sites. Every location is within $\beta$ of its assigned site. Give each bin constant intensity density $\lambda_m/\beta$ and retention $s_m$. This continuous model restricted to functions of bin counts reproduces the discrete model exactly.

On configurations of bounded total location $Y\le R$ there are at most $R/\delta$ points. The stationary laws of the binned and exact continuous models have likelihood ratio $1+o(1)$ uniformly there. Indeed the densities converge in ratio uniformly on compact sets, and the total masses converge by exponential tails; use the Poisson formula $e^{-\nu(\Omega)}\prod_i d\nu(x_i)/k!$ on configurations of $k$ points. The same comparison holds in joint integrals with both configurations bounded: represent the pair by the three independent shared and immigrant processes, whose densities satisfy the same estimates. Consequently Rayleigh quotients of nonnegative bin-count functions supported on bounded total location in either model agree up to $o(1)$ uniformly. It suffices to compare nonnegative functions since all kernels preserve nonnegativity and are positive semidefinite.

For the upper bound in (9) windows far to the right can be discarded uniformly. In the discrete model put $g=e^{\beta E_H/2}$. Then
$$
 (K_H g)/g=
 \exp\left(\sum_H\eta_m(e^{x_m/2}-1)\right)
 \prod_H(s_m+(1-s_m)e^{-x_m/2})^{a_m}
 \le C_\delta e^{-c'_\delta\beta E_H}.
$$
The sum in the exponential stays bounded, and the base in each factor is bounded by $e^{-c'_\delta x_m}$ for $x_m\ge\delta$, with $c'_\delta>0$. The weighted Schur test, or $2uv\le u^2 g(y)/g(x)+v^2g(x)/g(y)$ in the symmetric joint integral, bounds the norm on $\beta E_H>R$ by $C_\delta e^{-c'_\delta R}$. On bounded windows a bin-count function with discrete energy in a window of width $w-\varepsilon$ has continuous energy within $O_{\delta,R}(\beta)$ of that window. Enlarging to width $w$ and using the comparison proves the upper bound.

For the lower bound, approximate a nonnegative trial function by nonnegative continuous symmetric functions of finitely many point positions, compactly supported in the open window. These are dense by the decomposition into finite point counts and ordinary $L^2$ approximation on each count, including the empty configuration when eligible. Evaluating at the assigned grid points gives functions converging in $L^2$ under the continuous model and supported in the prescribed discrete window. The same comparison proves the lower bound. This proves (9).

## 7. Squeezing the constant

By independence and $0\le K_L\le I$ in operator order, the full window norm in (6) is at most the supremum of $b_\beta$ over windows of the same width: after replacing the low operator by the identity, fix the low configuration. The same argument applied to two continuum cutoffs shows $c_\delta(w)$ decreases as $\delta$ decreases. Thus $c_\delta(w)\to c(w)$ as $\delta\downarrow0$.

Write $a_t=\|D_t\|/\beta$. Using (6) with width $w-\varepsilon$ and then (9),
$$
 \limsup a_t\le \frac{c_\delta(w)}{w-\varepsilon}+O(w).
$$
Conversely, choose any fixed high window of width $w$ centered at $h$. Tensor a high-window test function with the low indicator in (8); its support lies in the full window of width $w+\varepsilon$ centered at $\beta t$. By (6), (8) and the second part of (9), taking the supremum over fixed high windows,
$$
 \liminf a_t\ge
 \frac{c_\delta(w)}{w+\varepsilon}\,[1-O(\sqrt\delta/\varepsilon)]-O(w).
$$
Use small enough $\delta$ for the bracket to be positive. Let $\delta\downarrow0$, then $\varepsilon\downarrow0$ at fixed $w$. Both bounds are $c(w)/w$ up to additive $O(w)$, uniformly as $w\downarrow0$. By (4) the sequence is bounded, so it converges and its limit is exactly (2).

## 8. Bounds and normalization

The total immigrant energy $U=E(B)$ has generating function
$$
 \mathbb E z^U=\exp\left(\sum_m\eta_m(z^m-1)\right)=
 \prod_{j\ge1}\frac{1-q^j}{1-zq^j}.
$$
This is the number of parts in the partition distribution proportional to $q^{|\pi|}$. Conjugation equates it in law to the largest part, so
$$
 p_b:=\Pr(U=b)=q^b\prod_{j>b}(1-q^j),\qquad b\ge0.
$$
In particular $p_b\le q^b\exp(-q^{b+1}/(1-q))\le(1-q)/(eq)$. Every row sum of the compressed Markov kernel on $E=t$ is bounded by $\sup p_b$ since immigration is independent of retained energy. Hence $C\le 1/e$.

For a lower bound test the indicator of $E=t$ itself. In the notation of §3, with $Z$ full stationary energy,
$$
 \|D_t\|\ge\sum_{b\ge0} p_b^2\,
 \frac{\Pr(E(A)=t-b)}{\Pr(Z=t)}.
$$
Uniformly on bounded ranges of $x=\beta b-\log(1/\beta)$ we have $p_b/\beta\to e^{-x-e^{-x}}$ by expanding the logarithm of the product (the summed quadratic error is $O(\beta)$ there). Also $\beta\,\mathbb E U=\beta\sum_m(e^{\beta m}-1)^{-1}=\log(1/\beta)+O(1)$ by splitting at $1/\beta$. Therefore the ratio tends uniformly to one there by (7). Divide by $\beta$, use Riemann sums and let these ranges increase to get $C\ge\int_{\mathbb R} e^{-2x-2e^{-x}}dx=1/4$.

Finally
$$
 \mathcal P(e^{-\beta})\sim
 \sqrt{\frac{\beta}{2\pi}}\exp\left(\frac{\pi^2}{6\beta}\right).
$$
For instance sum $-\log(1-e^{-x})+1_{\{x\le1\}}\log x$ at $x=m\beta$. Its continuous extension vanishes at zero and is piecewise smooth with integrable second derivatives and a finite slope jump, so the trapezoidal estimate gives its integral $(\zeta(2)-1)$ divided by $\beta$, up to $O(\beta)$. The subtracted log sum contributes $\beta^{-1}+\frac12\log(\beta/(2\pi))+O(\beta)$ by Stirling. Now (3) and $\|D_t\|\sim C\beta$ give (1).
