# Strict spectral monotonicity of one-sided Gaussian persistence

Research candidate, 17 December 2026. An independent proof audit passed; final priority checking remains separate. This is the one-sided half of Feldheim–Feldheim–Mukherjee's equality question in the finite-positive zero-frequency-density range. It uses a strict multishift smoothing inequality, not the opposed-cube argument in the separate small-ball manuscript.

## 1. Exact scope

For a centered stationary real Gaussian process with finite symmetric spectral measure \(\rho\) on \(\mathbb Z\) (spectral torus) or \(\mathbb R\), denote its persistence exponent above a fixed finite level \(\ell\in\mathbb R\) by
\[
\theta_\rho^\ell=-\lim_{T\to\infty}T^{-1}
  \log P\{f_\rho(t)>\ell,\ 0\le t\le T\}.
\]
Discrete time uses only integer \(t\). Assume the spectral log-moment condition \(\rho,\nu\in\mathcal L\) of Feldheim–Feldheim–Mukherjee (automatic in discrete time) and
\[
0<\rho'(0)<\infty,\qquad \nu'(0)=0,\qquad
\mu'(0):=\lim_{\epsilon\downarrow0}\mu([-\epsilon,\epsilon])/(2\epsilon).
\]
If \(\nu\) has a nonzero absolutely continuous component, then
\[
\theta_{\rho+\nu}^{\,\ell}>\theta_\rho^\ell
\quad\text{for every finite real level }\ell .                 \tag{1}
\]
There are no restrictions on the rest of \(\rho\) or \(\nu\). In conjunction with their Theorem 3(II), equality in this finite-density range occurs precisely when \(\nu\) is purely singular.

The finiteness of \(\rho'(0)\) matters in the formulation. If \(\rho'(0)=\infty\), allowed by their set \(\mathcal M\), and \(\nu'(0)=0\) with nonzero absolutely continuous component, their Theorem 1 gives \(\theta_{\rho+\nu}^\ell=0\) and their monotonicity gives \(\theta_\rho^\ell=0\). Thus in that degenerate range the unqualified strict-converse reading of Remark 4 cannot hold. The positive-radius ball equality problem is addressed separately; we do not use that proof here.

## 2. Spectral reductions and two sample estimates

Select a nonzero symmetric submeasure \(\nu_0\le\nu_{\rm ac}\) with bounded density, compact frequency support at positive distance from \(2\pi\mathbb Z\). Such a selection is possible because the increasing union of bounded sets avoiding successively smaller neighborhoods of \(2\pi\mathbb Z\) carries all absolutely continuous mass. On the spectral torus avoid 0. Denote the independent base and added processes by \(X=f_\rho\), \(Y=f_{\nu_0}\). Once strictness is proved for \(\nu_0\), apply Feldheim–Feldheim–Mukherjee monotonicity to add \(\nu-\nu_0\), which still satisfies \((\nu-\nu_0)'(0)=0\).

In discrete time write \(X_i^\circ=X(i)\), \(Y_i^\circ=Y(i)\). In continuous time write \(X_i^\circ=\int_i^{i+1}X(t)\,dt\), \(Y_i^\circ=\int_i^{i+1}Y(t)\,dt\) for integer \(i\). Use \(n\) such cells for a reference window, \(i=0,\ldots,n-1\). These averages avoid aliasing the base low-frequency condition. For fixed constants \(B_0,B_1\) independent of \(n\),
\[
{\rm tr}\,{\rm Cov}(X_i^\circ)_{0\le i<n}\le B_0n,\qquad
{\rm Var}\Big(\sum_{i=0}^{n-1} X_i^\circ\Big)\le B_1 n .       \tag{2}
\]
The trace bound is immediate from stationarity. For the sum use its physical-time Fourier multiplier \((e^{in\lambda}-1)/(i\lambda)\) in continuous time, or the geometric sum on the torus in discrete time. Its absolute value is bounded by \(C\min(n,|\lambda|^{-1})\) near zero and by a constant away from zero (on the torus use the fundamental interval). The finite zero-frequency density gives \(\rho([-\epsilon,\epsilon])\le C\epsilon\) for all small \(\epsilon\). The region \(|\lambda|\le1/n\) contributes \(O(n)\) to the variance; each dyadic annulus \(2^j/n\le|\lambda|\le2^{j+1}/n\) near zero contributes \(O(n2^{-j})\); the remainder is \(O(1)\). This proves (2).

The stationary Gaussian sequence \(Y_i^\circ\) has fixed variance \(\tau>0\), covariance tending to zero at large separation, and operator norm of every finite covariance matrix of distinct sites at most \(H<\infty\). In continuous time its original spectral density is multiplied by \(|\int_0^1e^{it\lambda}dt|^2\), which removes no positive-measure set; in discrete time it is unchanged. Before integer sampling it is a bounded compactly supported density. Its periodization on the torus is bounded, so the operator bound follows by Parseval exactly as in the small-ball manuscript; the covariance decay is Riemann–Lebesgue. No bound of this type is assumed for \(X\).

## 3. Strict smoothing on one collection of shifts

Let \(I_n=[0,n]\) in continuous time and \(I_n=\{0,\ldots,n-1\}\) in discrete time. Consider fixed, nonnegative integer shifts \(a_1,\ldots,a_m\) to be chosen, with \(m\) a fixed even positive integer. For a deterministic noise path \(y\) on a window containing all \(r+a_j+I_n\), write \(y^{(j)}(t)=y(r+a_j+t)\) and \(y_i^{(j),\circ}\) for its values or cell averages according to §2. Let
\[
h_n(z)=P\{X(t)+z(t)\ge\ell\text{ throughout }I_n\}.
\]
Use closed events for now. Let \(p_{\rm long}(y)\) be the conditional probability of base-plus-path persistence on any larger interval containing the indicated windows. Fix \(A>\theta_\rho^\ell+1\), and choose \(K>0\) so large that by (2)
\[
P\{\textstyle\sum_i X_i^\circ>Kn\}\le e^{-A n}=:\eta_n .
\]
This choice is independent of \(m\) and the eventual covariance cutoff. We will prove: there exist constants \(\gamma,c>0\) such that, with probability \(1-O(e^{-cn})\) over \(y=Y\), for each fixed \(r\), with uniform constants,
\[
(p_{\rm long}(Y)-\eta_n)_+
 \le e^{-\gamma n}h_n\Big(m^{-1}\textstyle\sum_j Y^{(j)}\Big).  \tag{3}
\]
Without restriction on \(Y\) the same inequality holds with \(\gamma=0\), even without subtracting \(\eta_n\).

**Mean cap and the exceptional subspace.** Observe \(X\) on any finite grid in \(I_n\) and jointly include its \(n\) sample averages (duplicate coordinates may be identified in discrete time). Let \(C_j\) be the event defined by the grid persistence constraints against \(y^{(j)}\), the additional sample constraints \(x_i^\circ+y_i^{(j),\circ}\ge\ell\), and \(\sum_i x_i^\circ\le Kn\); put \(q_j=P(X\in C_j)\) in this finite observation vector. The actual persistence event on the whole shifted window implies the finite point and sample constraints, including the averaged ones in continuous time. Stationarity and the mean-cap tail then give \(p_{\rm long}(y)\le q_j+\eta_n\) for each \(j\).

Choose \(B_Y=\sqrt H+1\); by Gaussian Lipschitz concentration, for \(y=Y\) all \(m\) bounds \(\|y^{(j),\circ}\|_1\le B_Y n\) hold with exception \(O(m e^{-c_Yn})\). Here \(\ell^1\) norm is \(\sqrt n\)-Lipschitz in Euclidean norm and its mean is at most \(\sqrt H n\). On this event every \(x^{(j)}\in C_j\), projected onto its \(n\) sample coordinates, obeys
\[
\|x^{(j),\circ}\|_1
=\sum_i x_i^{(j),\circ}+2\sum_i(-x_i^{(j),\circ})_+
\le Dn,\qquad D=K+2(|\ell|+B_Y).
\]
This bounds the \(\ell^1\) norm of their average \(\bar x^\circ\) by \(Dn\) as well.

Fix a spectral cutoff \(M\), to be chosen large. Let \(S\) be the eigenspace of the marginal covariance of \(X^\circ\) with eigenvalues \(>M\), let \(\Pi\) project onto \(S^\perp\), and note by (2) that \(\dim S\le B_0n/M\). For any collection \(x^{(j)}\in C_j\), if
\[
m^{-1}\sum_j\|\Pi(x^{(j),\circ}-\bar x^\circ)\|_2^2
       \le \epsilon^2 n,\qquad \epsilon=1/(100m),              \tag{4}
\]
write \(x^{(j),\circ}=\bar x^\circ+s_j+u_j\), with \(s_j\in S\) and \(u_j=\Pi(x^{(j),\circ}-\bar x^\circ)\). Then
\[
\sum_j\|u_j\|_1\le m\epsilon n,\qquad
\|s_j\|_1\le D_1 n,\qquad D_1=2D+1 ;
\]
the latter follows from \(\|u_j\|_1\le\sqrt m\,\epsilon n\le n\). Approximate each \(s_j\) by \(s_j'\) in a deterministic \(\epsilon n\)-net of the radius \(D_1n\) ball of the \(\ell^1\) norm on \(S\). Its cardinality is at most \((1+2D_1/\epsilon)^{\dim S}\), by the standard volume packing comparison in the normed subspace \(S\). Thus
\[
\sum_j\|x^{(j),\circ}-\bar x^\circ-s_j'\|_1
   \le 2m\epsilon n.                                          \tag{5}
\]

**No such exceptional tuple for typical noise.** For a fixed net tuple \((s'_j)_j\), put \(J_i=\{j:|s_{j,i}'|\le16D_1\}\). For at least \(7n/8\) indices \(i\), \(|J_i|\ge m/2\): indeed there are at most \(mn/16\) bad pairs \((i,j)\) by the \(\ell^1\) bounds. Set \(L_*=16D+16D_1-\ell+3\), and choose \(m\), still finite, so an iid sample of \(m/2\) normals of variance \(\tau\) has probability at least \(7/8\) of at least one value \(<-L_*-1\). This choice is possible since every finite lower Gaussian tail has positive probability; \(D,D_1,L_*\) did not depend on \(m\). Then choose the fixed shifts \(a_j=(j-1)a\) for a sufficiently large integer spacing \(a\). By the covariance decay in §2, the joint law of \((Y_{r+i+a_j}^\circ)_{1\le j\le m}\) tends to that iid sample law as \(a\to\infty\), uniformly in \(r,i\) by stationarity. Thus for every subset \(J\) of at least \(m/2\) indices the probability of such an extreme among \(j\in J\) is at least \(3/4\). There are finitely many subsets, so a single fixed \(a\) suffices.

Let \(\chi(u)=\min(1,\max(0,u))\) and set
\[
F_{(s'_j)}(Y)=
\sum_{i:|J_i|\ge m/2}\max_{j\in J_i}\chi(-L_*-Y_{r+i+a_j}^\circ).
\]
It has expectation at least \(21n/32\) and, as a function of the \(n\)-by-\(m\) array of site values, is \(\sqrt n\)-Lipschitz: the maximum of the scalar 1-Lipschitz functions is 1-Lipschitz in each row, and then use Cauchy–Schwarz across rows. Every distinct site in the array occurs at most \(m\) times. The linear repetition map has Euclidean operator norm at most \(\sqrt m\); distinct sites have covariance operator at most \(H\) by §2. Therefore Gaussian Lipschitz concentration gives
\[
P\{F_{(s'_j)}(Y)<n/2\}\le e^{-c_1 n}
\]
for a fixed \(c_1>0\) uniform over all deterministic net tuples and over \(r\). Choose \(M\) sufficiently large that \(m(B_0/M)\log(1+2D_1/\epsilon)<c_1/2\). The union bound proves that, except on probability \(O(e^{-c n})\), the noise has \(F_{(s'_j)}\ge n/2\) for every net tuple, as well as the earlier \(m\) \(\ell^1\) norm estimates. Call this the good event for shift \(r\).

If (4) held on the good event, apply it to the resulting approximants \(s'_j\). There must be at least \(n/2\) coordinates \(i\) at which some \(j\in J_i\) satisfies \(y_i^{(j),\circ}<-L_*\). Of these, all but at most \(n/16\) have \(\bar x_i^\circ\le16D\) by its \(\ell^1\) bound. At such a coordinate choose one such \(j\). Since \(x_i^{(j),\circ}\ge\ell-y_i^{(j),\circ}\) and \(|s_{j,i}'|\le16D_1\), we have \(x_i^{(j),\circ}-\bar x_i^\circ-s_{j,i}'\ge3\). This contradicts (5), which is at most \(2n/100\). Thus every collection of points in the \(C_j\)'s has projected average squared deviation \(>\epsilon^2 n\).

**Strict Prékopa–Leindler margin.** If the full Gaussian covariance \(\Sigma\) of the grid and sample vector is nondegenerate and \(g\) its density, then
\[
g(\bar x)=\prod_{j=1}^m g(x^{(j)})^{1/m}
  \exp\left[\frac1{2m}\sum_j\|x^{(j)}-\bar x\|_{\Sigma^{-1}}^2\right].
\]
The full precision norm dominates the sample precision norm, by the variational characterization used in the small-ball manuscript. The sample precision norm squared is at least \(M^{-1}\|\Pi\cdot\|_2^2\). Hence on the good event the exponent is at least \(\gamma n\) for \(\gamma=\epsilon^2/(2(M+1))>0\) (the spare \(+1\) permits regularization). The midpoint vector satisfies every grid persistence constraint for the averaged path. Applying the standard multi-input Prékopa–Leindler inequality to the restricted densities \(g1_{C_j}\) and the unrestricted-by-cap grid event for the averaged path therefore shows that
\[
\Big(\prod_j q_j\Big)^{1/m}
 \le e^{-\gamma n}P\{X(t)+m^{-1}\textstyle\sum_j y^{(j)}(t)\ge\ell
                       \text{ on the finite grid}\}.
\]
This also holds for singular covariances by adding independent covariance \(\delta I\) to this finite vector and letting \(\delta\downarrow0\). Use the same \(S\) from the unperturbed marginal: on \(S^\perp\) the perturbed marginal eigenvalues are at most \(M+1\) for \(0<\delta\le1\), so goodness and the margin are unchanged. Each boundary involved is a single coordinate or the cap on their sum; coordinate variances for the base observation process and its cell averages are positive, and if the sum has variance zero its value 0 is not the positive cap. Thus finite probabilities converge. In discrete time any repeated point/sample coordinate is used only once before regularization. Taking an increasing dense grid in the continuous window gives \(h_n\) for the closed event by continuity, without changing the good event or its probability. Since the conditional \(p_{\rm long}(y)-\eta_n\) is bounded by each \(q_j\), this proves (3). Without a goodness condition use ordinary Prékopa–Leindler on the \(m\) shifted finite-grid persistence probabilities, without sample constraints or cap, and then take the same limit. This proves the unpenalized assertion and is the standard smoothing comparison.

## 4. A second smoothing to keep the gain on averaging over the noise

Let \(L_n=\lfloor n^{3/4}\rfloor\) and \(T_n=n+a_m+L_n\). For every integer \(r=0,\ldots,L_n-1\), apply §3 inside the full interval \([0,T_n]\), with
\[
v_r(t)=m^{-1}\sum_jY(t+r+a_j),\qquad
\widetilde Y(t)=L_n^{-1}\sum_{r=0}^{L_n-1}v_r(t),
\qquad t\in I_n.
\]
Write \(G_r(Y)=1\) for the good event of §3. Since \(P(G_r=0)=O(e^{-c n})\) uniformly in \(r\), Markov's inequality, without independence, gives \(P\{\sum_r G_r<L_n/2\}=O(e^{-c n})\). For deterministic \(Y\), apply (3) and its unpenalized version for all \(r\), take their geometric mean, and apply ordinary log-concavity of \(h_n\) in the path translation (by finite grids and then limits). This gives
\[
(p_{\rm long}(Y)-\eta_n)_+
 \le \exp[-\gamma n L_n^{-1}\textstyle\sum_rG_r(Y)]\,h_n(\widetilde Y).
                                                                    \tag{6}
\]
This second averaging is important: an exceptional noise path cannot simply be upper bounded by 1, which would generally lose the base persistence exponent.

The normalized geometric sum from the \(r\)-averaging has modulus \(O(L_n^{-1})\) uniformly on the compact support of \(\nu_0\), at positive distance from \(2\pi\mathbb Z\). The first finite averaging factor has modulus at most 1. Thus \(\sup_t{\rm Var}\widetilde Y(t)=O(L_n^{-2})\). In discrete time the Gaussian tail and a union over sites show \(P(\sup_{I_n}|\widetilde Y|>\delta)\le Cn e^{-c_\delta L_n^2}\) for every fixed \(\delta>0\). In continuous time the same bound follows by Borell concentration on each unit interval: compact frequency support gives a continuous derivative with variance \(O(L_n^{-2})\), so \(E\sup_{[0,1]}|\widetilde Y|\le E|\widetilde Y(0)|+\int_0^1E|\widetilde Y'(t)|dt=O(L_n^{-1})\). The differentiable version follows, for example, by constructing the mean-square derivative from the spectral representation, using its continuous version (bounded frequencies yield the Gaussian moment estimates for continuity), and integrating it. The unit-interval concentration followed by the union gives the claimed estimate. Since \(L_n^2/n\to\infty\), this error is superexponential in \(n\).

On \(\sup|\widetilde Y|\le\delta\) we have \(h_n(\widetilde Y)\le p_{\rho,\mathrm{closed}}^{\ell-\delta}(n)\). Average (6) and use the good-fraction and smoothed-tail bounds to obtain
\[
p_{\rho+\nu_0,\mathrm{closed}}^\ell(T_n)
 \le (e^{-\gamma n/2}+O(e^{-c n}))\,
          p_{\rho,\mathrm{closed}}^{\ell-\delta}(n)
       + e^{-A n}+ Cn e^{-c_\delta L_n^2}.                    \tag{7}
\]
All gain constants before the choice of \(\delta\) are independent of \(\delta\). Feldheim–Feldheim–Mukherjee's Theorem 1 gives finite exponent existence here, and their Theorem 4(II) or Lemma 1.1 gives continuity in \(\ell\) when the zero-frequency density is finite positive. The closed and strict exponent conventions agree by squeezing the closed event at level \(\ell\) between strict events at levels \(\ell\) and \(\ell-\delta\) and using this continuity. Since \(T_n/n\to1\), choose \(\delta>0\) so small that the exponent loss in \(\theta_\rho^{\ell-\delta}\) is less than half of \(\min(\gamma/2,c,1)\). Also \(A>\theta_\rho^\ell+1\). Taking logarithmic exponents in (7) now gives \(\theta_{\rho+\nu_0}^\ell>\theta_\rho^\ell\), hence (1).

## 5. Priority and relationship

N. D. Feldheim, O. N. Feldheim and S. Mukherjee, [*Persistence and ball exponents for Gaussian stationary processes*, CPAM](https://onlinelibrary.wiley.com/doi/10.1002/cpa.22255), [authors' full PDF](https://u.cs.biu.ac.il/~feldhen/Papers/FFM.pdf), state the equality-converse question in Remark 4, monotonicity and equality for singular addition in Theorem 3, and ordinary pathwise smoothing in Lemma 1.2 / §3.2. The new input is the strict finite-window multishift smoothing margin and its second averaging in (6). The result keeps the original hypothesis \(\nu'(0)=0\), explicitly treats the finite-positive-density nondegenerate range and the infinite-density obstruction, and covers all finite levels in both time settings. No claim concerns zero-frequency density absent, zero, or undefined. Gaussian Prékopa–Leindler and Lipschitz concentration are standard. An initial targeted search did not surface a solution to this exact equality question; final literature review is separate from checking the proof.
