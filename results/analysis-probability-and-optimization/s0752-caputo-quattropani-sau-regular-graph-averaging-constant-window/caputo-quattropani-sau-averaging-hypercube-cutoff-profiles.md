# Exact hypercube cutoff profiles and the leading averaging noise

Proposed proof, 19 December 2026. A companion to the universal local-smoothness answer to Aldous–Lanoue §3.3(i). It concerns the different hypercube question §3.3(iii): [Caputo–Quattropani–Sau 2023, Theorem 1.1](https://arxiv.org/pdf/2212.08870#page=2) already answered this question by proving \(L^1\) and \(L^2\) cutoff at \(\frac12\log d\) with bounded windows. We sharpen the hypercube result **inside** that window, without claiming their cutoff as new. Their theorem on complete bipartite graphs did identify a profile, but that is a different graph family. The old coupled-walk identity and its perturbed Ehrenfest reduction are taken from their §3.

Let \(\eta_t\) be the rate-one edge averaging process on the \(d\)-cube started with all mass at 0, \(\pi_d\) uniform, and \(m_t=\mathbb E\eta_t\) the heat flow with coordinate flip rate \(1/2\). For \(a\in\mathbb R\), put \(t_d=\frac12\log d+a\) and \(c=e^{-a}\). Then, uniformly for \(a\) in compact sets,
\[
 \mathbb E\left\|\frac{\eta_{t_d}-m_{t_d}}{\pi_d}\right\|_{L^2(\pi_d)}^2
   = \frac{4c^2 e^{c^2}}{d}+o(d^{-1}).                                   \tag{1}
\]
Consequently the mean squared \(L^2\) distance and mean (unhalved) \(L^1\) distance have the exact cutoff profiles
\[
  \mathbb E\left\|\frac{\eta_{t_d}}{\pi_d}-1\right\|_2^2
    \longrightarrow e^{c^2}-1,\qquad
  \mathbb E\left\|\frac{\eta_{t_d}}{\pi_d}-1\right\|_1
    \longrightarrow 4\Phi_{\rm N}(c/2)-2 .                               \tag{2}
\]
Here \(\Phi_{\rm N}\) is the standard normal cdf. Both limits also hold in probability for the displayed random distances at each fixed \(a\). By point-mass extremality and cube transitivity, (2) also gives the worst-case expected mixing profiles over all initial probability masses. No almost-sure convergence over changing \(d\) is asserted.

## 1. The endpoint edge and its spectral perturbation

The pair of coupled walks used to compute \(\mathbb E\sum_x\eta_t(x)^2\) has independent coin tosses for the two walkers at every shared edge clock. Hamming distance \(j\) is a birth-and-death chain: relative to the Ehrenfest urn with upward rate \(d-j\) and downward rate \(j\), precisely the \(0\leftrightarrow1\) edge is slowed by a factor \(1/2\) in both directions. Indeed, while co-located the two walkers choose different endpoints of an incident edge with probability \(1/2\); when adjacent their shared edge coalesces them with that same probability. All other position-changing distance moves have the independent-clock rates. This is the reduction in CQS (3.1)–(3.3). The binomial measure \(\varpi(j)=2^{-d}\binom dj\) is reversible for both chains.

In \(L^2(\varpi)\) let \(D\) be minus the unperturbed generator, \(D'\) minus the slowed generator, and \(e_0=\mathbf1_{\{0\}}/\sqrt{\varpi(0)}\). The slowed edge removes half the quadratic form \(\varpi(0)d|f(0)-f(1)|^2\), and \(\langle D e_0,f\rangle=\sqrt{\varpi(0)}d(f(0)-f(1))\). Therefore
\[
 D'=D-\frac{D e_0\otimes D e_0}{2d}.                                     \tag{3}
\]
Choose the orthonormal eigenvectors of \(D\) with eigenvalues \(\lambda_k=2k\), \(0\le k\le d\), so that the coordinates of \(e_0\) are \(\sqrt{p_k}\), \(p_k=2^{-d}\binom dk\). One verification is to sum the degree-\(k\) Walsh characters of the product cube and divide by \(\sqrt{\binom dk}\); these symmetric functions are orthonormal, and at the origin have value \(\sqrt{\binom dk}\). The constant eigenspace is unchanged by (3), with weight \(p_0\).

On the mean-zero part, the eigenvalues \(\xi_k\) of \(D'\) solve
\[
    \sum_{l\ge1}\frac{\lambda_l^2 p_l}{\lambda_l-\xi}=2d.                 \tag{4}
\]
There is exactly one \(\xi_k\) in \((\lambda_{k-1},\lambda_k)\), including \(k=1\): the left side is strictly increasing between poles, and at \(\xi=0\) is \(d<2d\). There is no eigenvalue at a positive pole, since every component of \(D e_0\) there is nonzero. Put
\[
 \delta_k=\lambda_k-\xi_k,\quad S_k=\sum_{l\ne k}\frac{\lambda_l^2p_l}{\lambda_l-\xi_k},
 \quad U_k=\sum_{l\ne k}\frac{\lambda_l p_l}{\lambda_l-\xi_k},\quad
 V_k=\sum_{l\ne k}\frac{\lambda_l^2p_l}{(\lambda_l-\xi_k)^2}.
\]
An index 0 in these sums contributes zero. The squared spectral weight \(p'_k\) of \(e_0\) at \(\xi_k\) is, from the eigenvector \((D-\xi_k)^{-1}D e_0\),
\[
 \delta_k=\frac{\lambda_k^2p_k}{2d-S_k},\qquad
 \frac{p'_k}{p_k}
 =\frac{(1+\lambda_k U_k/(2d-S_k))^2}
        {1+\lambda_k^2p_k V_k/(2d-S_k)^2}.                              \tag{5}
\]

## 2. Uniform low-mode control and the correction term

For \(1\le k\le d/16\), we have \(\xi_k\le d/8\). Terms with \(l\ge d/4\) satisfy
\(\lambda_l^2/(\lambda_l-\xi_k)\le(4/3)\lambda_l\). The lower indices above \(k\) have denominator at least two and total binomial mass exponentially small, and the indices below \(k\) only lower \(S_k\). Since \(\sum_l\lambda_l p_l=d\), we obtain \(2d-S_k\ge d/2\) for large \(d\) and hence \(\delta_k\le C d p_k\). Uniformly over these \(k\), the latter is exponentially small. In particular every other denominator in (5) has absolute value at least one, and for \(l\ge d/4\) is at least \(3\lambda_l/4\). It follows that \(|U_k|+V_k\le C\) uniformly. Formula (5) now gives
\[
 \left|\frac{p'_k}{p_k}-1\right|\le C k/d+C p_k,\qquad 1\le k\le d/16 .    \tag{6}
\]
For each fixed \(k\ge1\) we have \(S_k=d+\xi_k+O_k(d^{-1})\) and \(U_k=1+O_k(d^{-1})\). For example use \(\lambda_l^2/(\lambda_l-\xi)=\lambda_l+\xi+\xi^2/(\lambda_l-\xi)\) and \(\lambda_l/(\lambda_l-\xi)=1+\xi/(\lambda_l-\xi)\), including \(l=0\) as zero on the left. The excluded pole's binomial mass is exponentially small, and the remaining inverse-denominator sum is \(O_k(d^{-1})\) by the same bulk and tail split. Together with (5), this gives
\[
             \frac{p'_k}{p_k}=1+\frac{4k}{d}+O_k(d^{-2}).                  \tag{7}
\]

CQS duality gives \(\mathbb E\|\eta_t/\pi_d\|_2^2=2^d\langle e_0,e^{-tD'}e_0\rangle\), while \(\|m_t/\pi_d\|_2^2=2^d\langle e_0,e^{-tD}e_0\rangle\). Their difference is exactly the annealed centered square in (1). For \(k\le d/16\), \(\delta_k t_d\) is exponentially small and
\[
  2^d p_k e^{-2k t_d}=\binom dk\, d^{-k} c^{2k}\longrightarrow c^{2k}/k! .
\]
Thus the contribution to \(d\) times the centered square from mode \(k\) tends to \(4k c^{2k}/k!\) by (7). It is bounded by \(C(k+1)c^{2k}/k!\) using (6) and the uniform exponential bound on \(\delta_k\). For \(k>d/16\), the two spectral sums after multiplication by \(d2^d\) are negligible: the weights sum to at most one and every \(\xi_k>2(k-1)\) by (4). All these estimates hold uniformly for \(a\) in a fixed compact set. Summing the dominated series gives (1).

## 3. Exact profiles

The deterministic density \(h_d=m_{t_d}/\pi_d\) is the product over coordinates of \(1+c d^{-1/2}\epsilon_i\), with \(\epsilon_i\) iid uniform signs when the vertex is sampled from \(\pi_d\). Therefore \(\|h_d-1\|_2^2=(1+c^2/d)^d-1\), which together with (1) gives the \(L^2\) mean limit. Also \(\log h_d\) obeys the elementary independent-sign CLT with mean \(-c^2/2\) and limiting variance \(c^2\), by a uniform Taylor remainder \(O(d^{-1/2})\) for bounded \(c\). The densities are uniformly bounded in \(L^2(\pi_d)\), so their unhalved \(L^1\) distances converge to
\(\mathbb E|e^{cG-c^2/2}-1|=4\Phi_{\rm N}(c/2)-2\), where \(G\) is standard normal (complete the square on \(G>c/2\)). Uniformity on compact \(a\) follows as well by the same argument along every sequence \(a_d\to a\).
The \(L^2\) mean estimate (1) bounds the expected \(L^1\) error by Cauchy–Schwarz and implies \(L^2\) error tending to zero in probability, giving both random profiles. Finally any initial mass is a convex combination of point masses. Under common clocks the process is linear in the initial mass, and convexity bounds \(\mathbb E\|\eta_t/\pi_d-1\|_p^p\) by the maximum over point masses. They all agree by transitivity.
