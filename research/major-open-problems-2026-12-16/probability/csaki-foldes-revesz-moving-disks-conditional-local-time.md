# Moving planar disks: conditional local-time maxima and the rare-entry law

**Research draft, 19 December 2026.** [Csáki–Földes–Révész (2005), §5.2(3), author PDF p. 28](https://arxiv.org/pdf/math/0401233#page=28) ask what happens to the maximum site local time in disks whose centers recede from the origin. We prove a deterministic-time joint entry-and-maximum law, including when a disk near a diffusive-distance center is hit with vanishing probability. This addresses the planar moving-disk clause for the radii below, not arbitrary offsets almost surely or the critical stretched-log radius. The moving-line question is separate.

Let \(S\) be planar nearest-neighbor simple symmetric random walk from \(0\) and \(L_n(x)=\sum_{j=0}^n\mathbf1_{\{S_j=x\}}\). Let \(B(z,R)=\{x\in\mathbb Z^2:|x-z|\le R\}\) for \(z\in\mathbb Z^2\), and let
\[
  \tau_z=\inf\{j\ge0:S_j\in B(z,R_n)\},\qquad
  M_z=\max_{x\in B(z,R_n)}L_n(x),\qquad K_m(z)=\sum_{j=0}^m\Pr_0(S_j=z).
\]
Here \(\tau_z,M_z\) refer to the current radius \(R_n\) and horizon \(n\), and an unvisited disk has \(M_z=0\).

**Theorem.** Suppose
\[
 R_n=o(\sqrt n),\qquad \log R_n/\sqrt{\log n}\longrightarrow+\infty,\qquad
 D_n=\log(n/R_n^2).
\]
For each finite \(A>0\), uniformly over all \(z\) with \(|z|\le A\sqrt n\),
\[
 \Pr_0\!\left(\left|\frac{M_z}{(\log R_n)^2}-\frac4\pi\right|>\epsilon
       \,\middle|\, \tau_z\le n\right)\longrightarrow0
 \quad(\epsilon>0).
 \tag{1}
\]
For every fixed \(t>0\), uniformly over \(R_n<|z|\le A\sqrt n\), the entry law is
\[
 \Pr_0(\tau_z\le\lfloor tn\rfloor)
        =(1+o(1))\frac{\pi K_{\lfloor tn\rfloor}(z)}{D_n}.
 \tag{2}
\]
For \(|z|\le R_n\) entry occurs at time zero with probability one.

In particular:
- If \(R_n<|z_n|=o(\sqrt n)\), the entry probability at time \(n\) is asymptotic to \(\log(n/|z_n|^2)/D_n\), and \(\tau_{z_n}/n\to0\) in probability conditional on entry. If this ratio tends to \(q\), then \(M_{z_n}/(\log R_n)^2\) converges in law to \((4/\pi)\operatorname{Bernoulli}(q)\). For \(R_n=n^{\alpha+o(1)}\) and \(|z_n|=n^{\beta+o(1)}\), with \(0<\alpha<1/2\) and \(0\le\beta<1/2\), the weight is \(q=\min\{1,(1-2\beta)/(1-2\alpha)\}\), including starts already inside.
- If \(|z_n|/\sqrt n\to a\in(0,\infty)\), define \(F_a(t)=\int_0^t e^{-a^2/s}\,ds/s\). Then \(D_n\Pr_0(\tau_{z_n}\le n)\to F_a(1)\), and conditional on entry
\[
  \left(\frac{\tau_{z_n}}n,\frac{M_{z_n}}{(\log R_n)^2}\right)
    \Longrightarrow \left(U_a,\frac4\pi\right),\qquad
  \Pr(U_a\le t)=\frac{F_a(t)}{F_a(1)}\quad(0\le t\le1).
 \tag{3}
\]
Unconditionally the normalized maximum tends to zero in this rare-entry case. If \(|z_n|/\sqrt n\to\infty\), the disk is unvisited with probability tending to one, by the displacement maximal inequality; no conditional assertion is made in that regime.

The hypotheses cover all fixed polynomial radii \(n^\alpha\) with \(0<\alpha<1/2\), as well as the original radii \(\exp((\log n)^\beta)\) for \(1/2<\beta<1\). For completeness §4 also gives the first-order law for a positive diffusive radius. The new assertion is the maximum profile conditional on entry at arbitrary bounded diffusive offsets. The first-entrance component is supplied directly in §2, without a strong approximation: its equivalents also follow from [Uchiyama's Brownian disk hitting asymptotics, Theorem 3 and Remark 4, arXiv PDF p. 3](https://arxiv.org/pdf/1007.4633#page=3), Brownian scaling and [logarithmic-error strong coupling, §2.4](https://math.uchicago.edu/~lawler/lerw_blv_jan14.pdf#page=15). Indeed sandwich the disk radii by \(R_n\pm C\log n\) after coupling a linearly interpolated walk to Brownian motion of covariance \(I/2\) per unit time; the error probability can be \(O(n^{-2})\), the lattice-time discrepancy costs at most one extra unit of radius, and \(R_n\gg\log n\). Uchiyama's fixed-radius Brownian result is used after scaling by the squared radius. His Remark 3 discusses the lattice *single-point* analogue. Neither a hitting theorem nor the global maximum theorem alone controls the conditional disk maximum in (1).

## 1. Planar heat sums, including the lattice parity

The two rotated coordinates \(S_{k,1}+S_{k,2}\) and \(S_{k,1}-S_{k,2}\) are independent ordinary one-dimensional simple symmetric walks. Thus \(p_k(w)=\Pr_0(S_k=w)=0\) off the parity \(k\equiv w_1+w_2\bmod 2\). On that parity Stirling's formula, uniformly on \(|w|\le C\sqrt k\) for each fixed \(C\), gives
\[
 p_k(w)=\frac{2}{\pi k}e^{-|w|^2/k}(1+o_C(1)).
 \tag{4}
\]
The product of one-dimensional Gaussian upper bounds gives, for all \(w\) and \(k\ge1\),
\[
 p_k(w)\le \frac{C_1}{k}\exp(-c_1|w|^2/k).
 \tag{5}
\]
For example, the one-dimensional bound is obtained by dividing the sum into two halves: one half has absolute value at least half the target distance, its probability tail is sub-Gaussian by the bounded-increment exponential bound, and the other half's mass is at most \(C/\sqrt k\) by the binomial formula. Formula (4) has the factor two from periodicity; when summing over time this is exactly canceled by the parity restriction.

Uniformly for \(R_n-1\le |w|\le R_n\) and each fixed \(t>0\), (4)–(5) imply
\[
 K_{\lfloor tn\rfloor}(w)=(1+o(1))D_n/\pi.
 \tag{6}
\]
Indeed the contribution of \(k<|w|^2\) is \(O(1)\) by (5), and for \(k\ge |w|^2\) we may use the compact-uniform (4). The error from replacing \(e^{-|w|^2/k}\) by one is bounded by \(C|w|^2\sum_{k\ge |w|^2}k^{-2}=O(1)\), and the admissible harmonic sum is \(\log(tn/|w|^2)+O(1)=D_n+O_t(1)\). The local-limit relative error is \(o(1)\) uniformly over all the contributing \(k\ge(R_n-1)^2\), so its accumulated error is \(o(D_n)\), even if \(D_n\) grows arbitrarily slowly.

The same argument gives \(K_{\lfloor tn\rfloor}(z_n)\sim \pi^{-1}\log(n/|z_n|^2)\) when \(R_n<|z_n|=o(\sqrt n)\), since this logarithm tends to infinity. In the diffusive regime \(|z_n|/\sqrt n\to a>0\), (4) on \(k\ge b n\), parity Riemann summation, and then (5) for \(k<bn\) as \(b\downarrow0\) give
\[
 K_{\lfloor tn\rfloor}(z_n)\longrightarrow \pi^{-1}F_a(t).
 \tag{7}
\]
The small-time sum is bounded by a constant times \(\int_0^{2b} e^{-c a^2/s}\,ds/s\), which tends to zero. Finally for every fixed \(t>0\), (4) summed on \([tn/2,tn]\) yields a positive constant lower bound for \(K_{\lfloor tn\rfloor}(z)\), uniformly on \(|z|\le A\sqrt n\). For every \(0<h<t/2\), (5) gives \(K_{\lfloor(t+h)n\rfloor}(z)-K_{\lfloor tn\rfloor}(z)\le C_t h+o(1)\), uniformly, and the corresponding backward difference has the same bound. These absolute bounds also control *relative* differences, because of the constant lower bound.

## 2. Renewal at the first disk entry

For \(|z|>R_n\), the first entrance of the nearest-neighbor walk is through the shell \(R_n-1\le|S_{\tau_z}-z|\le R_n\). The walk cannot visit the center before entry, and the strong Markov property gives, for integer \(m\),
\[
 K_m(z)=
 \mathbb E_0\!\left[\mathbf1_{\{\tau_z\le m\}}
                 K_{m-\tau_z}(z-S_{\tau_z})\right].
 \tag{8}
\]
Use \(m=\lfloor tn\rfloor\) and monotonicity of the inner Green sum to get the lower bound
\(\Pr(\tau_z\le m)\ge K_m(z)/\sup_{\rm shell}K_m\).
Use (8) at \(m+\lfloor hn\rfloor\) and restrict the expectation to \(\tau_z\le m\) to get the upper bound
\(\Pr(\tau_z\le m)\le K_{m+\lfloor hn\rfloor}(z)/\inf_{\rm shell}K_{\lfloor hn\rfloor}\).
By (6) both shell denominators are \((1+o(1))D_n/\pi\) at fixed \(t,h\). By the last paragraph of §1, the ratio of upper to lower numerators is at most \(1+C_{A,t}h+o(1)\), including when \(K_m(z)\) is only bounded below by a constant. Send \(n\to\infty\) before \(h\downarrow0\) to prove (2) uniformly. Equations (6)–(7) and the subdiffusive heat sum prove the stated specializations of the entry law.

In particular for \(0<h<1/2\), uniformly over \(|z|\le A\sqrt n\),
\[
 \Pr_0(\tau_z>(1-h)n\mid \tau_z\le n)
       \le C_A h+o(1).
 \tag{9}
\]
Indeed for outside starts apply (2) to \(t=1-h,1\) and use the backward heat-sum difference and the positive lower bound; for inside starts the probability is zero. This removes late hits even when the total event in the conditioning has order \(1/D_n\).

## 3. Local-time profile after entry

**Upper bound.** Time before \(\tau_z\) adds no sites to the maximum. By the strong Markov property on \(\{\tau_z\le n\}\), it is sufficient to bound the maximum for a new walk started anywhere in \(B(z,R_n)\) and run for \(n\) more steps. Use the annular rounds in the [centered-disk companion, (6) and (8)](./csaki-foldes-revesz-planar-disk-maximal-local-time.md). These estimates are uniform over these starting points: the initial-round moment only uses the bound one on its probability of hitting a tested site, and the round-count estimate starts its geometric bound from the first outer exit. To recall the parameters, put \(\lambda_R=\log R_n\). The maximum over the initial and next \(m\) full rounds has upper tail at \(v\) bounded by
\[
 C_\zeta \exp\!\left(2\lambda_R
       -(1-\zeta)\pi v/(2\lambda_R)+C_\zeta m/\lambda_R\right).
\]
The probability more than \(m\) rounds have entered by \(n\) is at most \((1-c/\log n)^m\), uniformly if \(R_n\le \sqrt n\). Choose integers \(m=m_n\) with \(\log n\ll m\ll(\log R_n)^2\), possible by hypothesis. At \(v=(4/\pi+\epsilon)\lambda_R^2\), choose \(\zeta\) small relative to \(\epsilon\). Both error bounds then tend to zero uniformly. Conditioning on the entry history does not alter this upper estimate, as remaining time is at most \(n\).

**Lower bound.** For any fixed \(h>0\) and every starting point in the disk, with probability \(1-o(1)\) the walk enters \(B(z,R_n/2)\) within \(hn/2\) steps. To see the only nontrivial case, choose \(L_n\) with \(R_n\ll L_n\ll\sqrt n\), stop between the inner disk and exit from \(B(z,L_n)\), and use the planar potential kernel \(a(w)=(2/\pi)\log |w|+C_0+O(|w|^{-2})\), harmonic off zero. Inner and outer stopped positions are in the one-step shells about their respective radii. The starting potential exceeds the minimum inner-shell potential by at most an absolute constant, whereas the minimum outer-shell potential exceeds it by \((2/\pi)\log(L_n/R_n)+O(1)\to\infty\). Optional stopping bounds escape first by \(O(1/\log(L_n/R_n))\). The stopped duration is at most the exit time from \(B(z,L_n)\), which has expectation at most \((L_n+1)^2\) by the squared-displacement martingale. Both bounds are uniform over starting points; a start already in the inner disk needs no wait.

Thereafter run for \(k_n=\lfloor R_n^{2-\zeta}\rfloor\) steps, with fixed \(0<\zeta<1\). This is \(o(n)\), and the probability that this portion leaves \(B(z,R_n)\) is \(O(k_n/R_n^2)=o(1)\) by the displacement maximal inequality. The whole-plane maximum for these \(k_n\) steps, regardless of the starting point by translation, is \((1/\pi+o_{\Pr}(1))(\log k_n)^2\) by [Dembo–Peres–Rosen–Zeitouni (2001), Theorem 1.1](https://www.math.csi.cuny.edu/~rosen/64-erdos-taylor.pdf#page=2). Thus, with probability \(1-o(1)\) uniformly over entry positions, the subsequent \(hn\) steps contain within the disk a site of local time at least \(((2-\zeta)^2/\pi-o(1))(\log R_n)^2\). For \(\tau_z\le (1-h)n\) these steps are available. Apply the strong Markov property at the actual entry, then (9), and finally send \(h,\zeta\downarrow0\). This proves the lower half of (1). Together with (7) and (2) it also gives the conditional joint convergence (3).

## 4. Positive diffusive radius

If \(R_n/\sqrt n\to r\in(0,\infty)\) and \(|z_n|/\sqrt n\to a\in[0,\infty)\), there is the separate first-order law
\[
 \frac{M_{z_n}}{(\log n)^2}
 \Longrightarrow \frac1\pi\,\operatorname{Bernoulli}
 \left(\Pr\bigl(W[0,1]\cap\overline B((a,0),r)\ne\varnothing\bigr)\right),
 \tag{10}
\]
where \(W\) is planar Brownian motion with covariance \(I/2\) per unit time. Indeed by the invariance principle and rotation symmetry (take subsequences of the directions of \(z_n\)), the walk entry probability tends to the indicated Brownian probability. Brownian hitting a disk before the terminal time enters its interior immediately by regularity of the circle, and a first hit at time 1 has probability zero since the Gaussian endpoint gives no mass to the circle. These facts also apply to a start on the circle, with immediate entrance, and justify the open/closed event sandwich. On a hit of \(B(z_n,R_n-b\sqrt n)\) by time \((1-h)n\) for fixed small \(b,h>0\), there is room for the first \(\lfloor n^{1-\zeta}\rfloor\) following steps to lie inside the original disk with probability \(1-o(1)\). Their full maximum supplies the lower coefficient \((1-\zeta)^2/\pi\). Let \(b,h,\zeta\downarrow0\) and use the whole-plane maximum for the upper coefficient \(1/\pi\). The same sandwich shows convergence in probability to \(1/\pi\) under disk entry, whose limiting probability is positive for finite \(a\).
