# Full lamplighter profiles on rectangular discrete tori

Same-package companion to the binary-lamplighter solution of Montenegro–Tetali Open Problem 4. This is a finite profile, uniform in all aspect ratios at fixed base dimension, not a mixing-time or infinite-wreath-product claim.

Write \(V=\prod_{i=1}^{d}\mathbb Z/n_i\mathbb Z\), \(n_i\ge2\), \(N=|V|\), \(L=\max_i n_i\). Use the simple walk choosing a coordinate uniformly and a signed step uniformly (with the natural repeated choices when \(n_i=2\)). The lamp states, switch–walk–switch transition and variance-normalized spectral profile \(\Lambda\) are as in the main note. Put \(M=N2^N\), \(k=1+\log_2 m\), \(\ell=\max(1,\log_2(M/m))\), and define
\[
 B(R)=\prod_{i=1}^{d}\min(n_i,R)\quad(R\ge1),\qquad
 R_s=B^{-1}(s)\in[1,L]\quad(1\le s\le N),
 \qquad J(s)=\int_{R_s}^{2L}\frac{R}{B(R)}\,dR.
\]
The inverse is on \([1,L]\), where the volume function is strictly increasing. Then uniformly over all rectangular tori in fixed dimension \(d\) and integers \(1\le m\le M\),
\[
 \boxed{\ \Lambda(m/M)\asymp_d
 \begin{cases}
 R_k^{-2}, & m\le2^{N/2},\\
 [N J(\ell)]^{-1}, & m>2^{N/2}.
 \end{cases}\ }
\tag{1}
\]
The used \(k,\ell\) lie in \([1,N]\) in their respective regimes. When all \(n_i=n\), the smaller-domain estimate is \( (1+\log m)^{-2/d}\); the larger-domain estimate is \(n^{-2}\) at \(d=1\), \(1/[N\log(eN/\ell)]\) at \(d=2\), and \(\ell^{1-2/d}/N\) at \(d\ge3\). In particular the macroscopic support regime is not obtained by continuing the infinite-wreath logarithmic power.

**Prior.** Infinite-wreath small-support powers already follow from Erschler's isoperimetry and are recorded for the \(L^2\) profile in [Bendikov–Pittet–Sauer, Table 1.4](https://arxiv.org/abs/0901.0271); compare [Saloff-Coste–Zheng (2018), Example 3.7](https://ems.press/content/serial-article-files/38696#page=15) for the wreath lower bound. [Peres–Revelle](https://doi.org/10.1214/EJP.v9-198) and [Komjáthy–Miller–Peres](https://doi.org/10.1214/13-AIHP547) give mixing/relaxation bounds, and [Abakumov et al.](https://arxiv.org/abs/1011.1764) a finite torus log-Sobolev estimate. The claim here is the whole finite profile, including the near-full-domain curve and arbitrary changing aspect ratios. Targeted literature searches did not locate that exact scope.

## 1. Base scales and two finite estimates

For brevity write \(D=I-P\), and \(\mathcal D(h)=\langle h,Dh\rangle\) in uniform base measure. We will use the following scale properties. The volume is doubling, \(B(2R)\le2^d B(R)\). For \(1\le s,t\le N\) with \(s/t\) bounded above and below, the radii have bounded ratio: when \(R'\ge R\) and \(R'\le L\), one longest coordinate alone gives \(B(R')/B(R)\ge R'/R\). Also \(R_s\ge(s/N)L\), since \(B(R)\le NR/L\). The integral \(J(s)\) is decreasing, comparable at bounded ratios of \(s\), and
\[
 J(s)\ \gtrsim_d\ R_s^2/s+L^2/N,\qquad
 J(s)\asymp_{d,c} L^2/N\quad(s\ge cN).
\tag{2}
\]
For the first term integrate over \([R_s,2R_s]\) and use doubling, and for the second over \([L,2L]\). Bounded-ratio comparability follows by bounding the removed interval between comparable lower radii by a constant times \(R_s^2/s\) at the larger radius. If \(s\ge cN\) then \(R_s\ge cL\) and \(B(R)\ge c^dN\) for \(R\ge R_s\), proving the last assertion. For small \(\ell\), specifically \(\ell\le c^dN\) with \(1/L\le c\le1\), the reverse useful bound \(R_\ell\le cL\) follows from \(B(cL)\ge c^dN\).

The base gap is \(\asymp_d L^{-2}\), and its rate-one heat kernel obeys
\[
  p_t(x,y)\le C_d/B(\sqrt{1+t}).
\tag{3}
\]
Indeed, the continuous-time generator is the sum of coordinate generators scaled by \(1/d\); its heat kernel factors. On an \(n\)-cycle, \(1-\cos(2\pi j/n)\ge c\min(j,n-j)^2/n^2\). The Fourier Gaussian sum bounds the one-coordinate heat kernel by \(C_d/\min(n,\sqrt{1+t})\). The same eigenvalues give the gap.

**Small allowed domain.** The least Dirichlet quotient with support of size at most \(s\le N/2\) is \(\asymp_d R_s^{-2}\). For \(s\le c_d N\) choose \(R=R_{C_ds}\le L\) where the constant is sufficiently large that at time \(R^2\) the heat kernel restricted to the support has row sum at most \(1/2\) by (3). It is symmetric, so its norm is at most \(1/2\). Then \(\langle h,(I-e^{-R^2 D})h\rangle\ge\|h\|_2^2/2\) there, while the left side is at most \(R^2\mathcal D(h)\). Use bounded-ratio comparability of radii. For \(s>c_d N\) the gap gives the same lower bound because variance is at least half the squared norm of a test supported on \(\le N/2\) sites and \(R_s\gtrsim_d L\). For the upper bound take a box with side cardinalities \(\lfloor\min(n_i,R_s)\rfloor\), hence at most \(s\) sites. Use a product of consecutive interval Dirichlet sine functions, constant on full cyclic factors. Each nonsaturated coordinate contributes at most \(C/R_s^2\) in its one-coordinate Rayleigh quotient, including a singleton, so the product works.

**Small killed domain.** For any \(A\subset V\) of \(1\le s<N\) sites, every test vanishing on \(A\) has
\[
 \mathcal D(h)\ \ge\ c_d[NJ(s)]^{-1}\|h\|_2^2 .
\tag{4}
\]
Put \(v=1_A-s/N\). The nonnegative centered covariance \(\langle v,e^{-tD}v\rangle\) is at most \(\min(s/N,C_ds^2/(N B(\sqrt{1+t})))\) by (3). Integrate up to \(L^2\), splitting at \(R_s^2\): the integral is at most
\[
 C_d(s^2/N)\left[R_s^2/s+\int_{R_s}^{2L}R/B(R)\,dR\right].
\]
Beyond \(L^2\) the covariance is at most its value there, bounded by \(C_d(s/N)^2\), times the gap exponential, so adds at most \(C_ds^2L^2/N^2\). By (2),
\(\langle v,D^{-1}v\rangle\le C_d (s^2/N)J(s)\) on the mean-zero subspace. Since \(h=0\) on \(A\), energy Cauchy–Schwarz gives \((s/N)^2|\bar h|^2\le\mathcal D(h)\langle v,D^{-1}v\rangle\). Add the variance bound from the gap and use \(NJ(s)\gtrsim L^2\), proving (4).

For the matching upper construction when \(s\le c_d N\), use the maximum of the cyclic coordinate distances from zero, denoted \(\rho(x)\). The box \(\{\rho\le R\}\) has size between \(B(R)\) and \(C_dB(R)\) for integer \(R\ge1\). Start at \(R_0=\lceil R_s\rceil\le2R_s\). Take \(c_d\) small enough that \(R_s\le L/64\), so \(R_0\le L/32\). Set \(R_j=2^j R_0\) up to the last \(R_q\le L/8\), so \(q\ge1\) and \(R_q>L/16\). A test \(h\) is zero on the first box, which has at least \(s\) sites, and one outside the last box. On each annulus \([R_j,R_{j+1}]\) make it linear in \(\rho\) with increment
\[
 a_j=\frac{R_j^2/B(R_j)}{\sum_{i=0}^{q-1}R_i^2/B(R_i)}.
\]
An edge changes \(\rho\) by at most one; integer annular radii ensure each nonconstant edge is accounted for on one shell. There are at most \(C_d B(R_j)\) such edges per shell, since that shell lies in the doubled box. Thus \(\mathcal D(h)\le C_d/[N\sum_{i<q}R_i^2/B(R_i)]\), and \(h\) has squared norm \(\gtrsim 1\) since the longest coordinate alone leaves the last box with constant probability. The dyadic sum is comparable to \(J(s)\): each shell integrates \(R/B(R)\) at the order of its summand; the omitted initial interval \([R_s,R_0]\) costs at most a constant times the first summand; the terminal interval \([R_q,2L]\) costs at most a constant times \(L^2/N\), dominated by the final summand since \(R_{q-1}>L/32\). This is uniform in the aspect ratios.

## 2. Transfer to the full lamp profile

Use the two forms, Walsh soft-killing comparison, and the Fourier trimming argument of the main note, §§1 and 3. These arguments only require reversibility, uniform base measure and a base gap; no product log-Sobolev assumption enters the trimming itself. In particular, for \(\|f\|_2=1\) and \(r=m/M\le1/2\), either its Dirichlet form is \(\gtrsim_d L^{-2}\) or a fixed fraction of its squared norm lies in modes \(S\) with
\[
 |S|\ge c\min(\log(1/r),N)
\]
for an absolute \(c>0\). In the latter case use (4) and the soft-kill comparison on each of these modes. At \(S=V\) the direct lamp penalty suffices. For \(m>2^{N/2}\), comparability in (2) gives the lower bound \(c_d/(NJ(\ell))\). For \(m\le2^{N/2}\), this argument gives \(\gtrsim_d L^{-2}\) since the displayed mode bound is \(\gtrsim N\). When \(r>1/2\), use variance and the gap: nonempty Walsh modes have at least \(c_d/(N J(1))\) by (4), whereas the mean-zero part of the empty mode has the base gap. This is precisely the required bound since \(\ell=1\).

For the stronger small-domain bound, use the orientation of the induced lamp-configuration graph from the main note, §4. For functions of unit squared norm, either the switch form is bounded below by an absolute constant, or the oriented outgoing marks \(B_\eta\), each of size \(\le k\), carry averaged squared mass \(U\ge1/6\). In the latter case write \(A_\eta=\|f(\eta,\cdot)\|_2^2\), \(U_\eta=\|1_{B_\eta}f(\eta,\cdot)\|_2^2\) in the uniform base measure, and retain fibers having \(U_\eta\ge A_\eta/12\). These retain total marked mass at least \(1/12\). In each retained fiber use \(g_\eta=(|f(\eta,\cdot)|-\alpha_\eta)_+\) with \(\alpha_\eta=\sqrt{A_\eta N/(48k)}\). Omit zero fibers. By the triangle inequality restricted to \(B_\eta\), its squared norm is at least \(U_\eta/4\), because the truncation removes at most \(\alpha_\eta\sqrt{k/N}\le\sqrt{U_\eta}/2\) from that norm. Its support has size at most \(48k\) by Markov's inequality, and truncation can only decrease each base-edge energy. If \(48k\le N/2\), the small-allowed-domain estimate in §1 gives a lower bound \(\gtrsim_d R_{48k}^{-2}\asymp_d R_k^{-2}\) after averaging. Otherwise \(R_k\gtrsim L\) and the earlier \(L^{-2}\) estimate applies. The first case of switch form bounded below also suffices because \(R_k\ge1\).

For the upper bound when \(m\le2^{N/2}\), take the allowed-domain box test for \(s=\lfloor(\log_2 m)/2\rfloor\) and allow precisely its box lamps to vary. This uses at most \(s2^s\le m\) states, has zero switch cost, and yields \(O_d(R_k^{-2})\) by the bounded ratio of scales. Use a single state if \(m<4\). For \(m>2^{N/2}\) and \(\lceil\ell\rceil\le c_dN\), take the killed-domain test of §1 for \(s=\lceil\ell\rceil\) and pin to zero all lamps in its inner box. This uses at most \(N2^{N-s}\le m\) states and has zero switch cost; its quotient is \(O_d(1/[N J(\ell)])\). If \(\lceil\ell\rceil>c_dN\), the desired order is \(L^{-2}\) by (2) for all sufficiently large \(N\), and is attained by the free-box construction at \(s=\lfloor N/4\rfloor\), since its support is already \(\le2^{N/2}\). The bounded \(N\) cases may be absorbed in the constants; all tests used for the upper have support measure at most \(1/2\) or can use the one-state test. This proves (1).
