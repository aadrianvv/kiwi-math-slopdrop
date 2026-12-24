# The first small-drift correction for the Rough Mount Fuji threshold

*Same-package annex. Uniform fitness noise only. Independently checked; no external peer review.*

Let \(m_c(\theta)\) be the critical Galton–Watson mean in [De Armas Bellon–Roberts, arXiv:2603.29561v2, Theorem 1.2 and Proposition 4.7](https://arxiv.org/pdf/2603.29561v2#page=3), equivalently the smallest positive root of their \(Q_\theta\). Then
\[
 m_c(\theta)=\frac{1}{e\theta}
             \left[1+\frac{\pi^2}{2}\theta^2+o(\theta^2)\right]
                          \qquad(\theta\downarrow0).
\tag{1}
\]
In particular this proves the numerical asymptotic \(\theta m_c(\theta)\to1/e\) in their Remark 1.3, and gives the first correction. Writing \(\theta_c(B)\) for the inverse threshold at branching factor \(B\) (for trees, the infimum threshold, irrespective of survival at equality), it gives
\[
       \theta_c(B)=\frac1{eB}+\frac{\pi^2}{2e^3B^3}+o(B^{-3})
                          \qquad(B\to\infty).
\tag{2}
\]
No further expansion or boundary-layer estimate is claimed.

**Priority scope.** The exact threshold polynomial and its spectral characterization are De Armas Bellon–Roberts's. A small-deviation confinement rate of Brownian origin is classical; the proof below gives just the discrete block convergence needed here. There is also an exact hard-rod interpretation: with \(L=1/\theta\),
\[
 Q_\theta(m)=\Xi_L(-m\theta),\qquad
 \Xi_L(z)=\sum_{j=0}^{\lfloor L\rfloor+1}
                    \frac{z^j}{j!}(L-j+1)^j .
\]
This is the unit-exclusion hard-rod grand partition polynomial for centers in an interval of length \(L\): subtract successive spacings of one in the ordered configuration simplex. The closest negative root thus tends to the classical Tonks edge \(-1/e\). Credit [Hiis Hauge–Hemmer (1963)](https://doi.org/10.1016/S0031-8914(63)80242-6) for the old hard-rod edge, as stated and used in [Brydges–Imbrie (2003), Corollary 1.2](https://uva.theopenscholar.com/files/john-imbrie/files/brydgesimbrieannals2003.pdf#page=4). The thermodynamic limit by itself does not compute the position of the first finite-volume zero to order \(L^{-2}\). The older 1963 full text was not accessible in this check; no categorical novelty claim is made for the equivalent finite-volume hard-rod coefficient. The result here is the explicit derivation of (1)–(2) for the accessibility threshold.

## 1. An exact conjugacy to a centered killed walk

The one-particle mean operator for uniform noise is
\[
          (K_\theta f)(x)=\int_{(x-\theta)_+}^{1}f(y)\,dy,
             \qquad x\in[0,1].
\]
The cited Proposition 4.7 proves \(r(K_\theta)=1/m_c(\theta)\) on \(C[0,1]\). Put \(L=1/\theta\) and \(f(\theta u)=e^{-u}g(u)\), an invertible linear change between the two spaces of continuous functions for each fixed \(L\). Directly,
\[
 \begin{split}
 e^s (K_\theta f)(\theta s)
   &=\theta\int_{\max(0,s-1)}^L e^{s-u}g(u)\,du\\
   &=e\theta\,\mathbb E\!\left[g(s+E-1)\,1_{\{0\le s+E-1\le L\}}\right],
                 \quad E\sim\operatorname{Exp}(1).
 \end{split}
\tag{3}
\]
Denote the killed operator in the expectation by \(P_L\) on \(C[0,L]\). Thus \(r(K_\theta)=e\theta\,r(P_L)\). The walk underlying \(P_L\) has centered increments of variance one.

## 2. Two spectral bounds from whole diffusion blocks

Fix a real \(A>0\), \(n=\lfloor A L^2\rfloor\), and \(I=[1/3,2/3]\). Let \(W\) be the walk and \(\tau_L\) its first exit from \([0,L]\). Set
\[
 g_L(A)=\sup_{s\in[0,L]}P_s(\tau_L>n),\qquad
 b_L(A)=\inf_{s\in LI}P_s(\tau_L>n,\ W_n\in LI).
\]
Positivity gives \(\|P_L^n\|_{\infty\to\infty}=g_L(A)\), proving \(r(P_L)^n\le g_L(A)\). For the reverse bound, start in \(LI\) and require each of \(j\) successive blocks to stay in \([0,L]\) and end in \(LI\). The Markov property gives probability at least \(b_L(A)^j\). Hence \(\|P_L^{jn}\|\ge b_L(A)^j\); the spectral radius formula as \(j\to\infty\) gives \(r(P_L)^n\ge b_L(A)\). The lower argument uses the norm applied to the continuous function \(1\), not an indicator in the domain of the operator.

The functional central limit theorem gives
\[
 \begin{split}
  g_L(A)&\longrightarrow g(A)=\sup_{x\in[0,1]}P_x(\tau>A),\\
  b_L(A)&\longrightarrow b(A)=\inf_{x\in I}P_x(\tau>A,\ B_A\in I),
 \end{split}
\]
where \(B\) is standard Brownian motion and \(\tau\) its first exit from \((0,1)\). Here the convergence of the two extrema is uniform in the required starting ranges: along any sequence \(s_L/L\to x\), the linearly interpolated walk on time mesh \(L^{-2}\), extended constantly from \(n/L^2\) to \(A\), converges to Brownian motion started at \(x\). The path minimum, maximum, and terminal value characterize the events above. Reflection gives zero probability of exactly touching either boundary as the relevant extremum, including at a boundary start where survival has probability zero; the terminal normal law has no atom at either endpoint of \(I\). Thus the associated event probabilities converge along every such sequence. Compactness of the starting ranges, with approximate maximizing or minimizing sequences, gives the two displayed limits.

Finally the Brownian Dirichlet heat kernel on \((0,1)\) has principal eigenvalue \(\pi^2/2\) for the negative generator and eigenfunction \(\sin(\pi x)\). The sine-series expansion bounds \(g(A)\) above by \(C e^{-\pi^2 A/2}\) and \(b(A)\) below by \(c e^{-\pi^2 A/2}\) for all large \(A\), since the eigenfunction is bounded below on \(I\) and the higher terms decay faster uniformly. Since \(b(A)\le g(A)\), both logarithmic rates equal \(-\pi^2/2\). Taking logs of the block spectral bounds, first sending \(L\to\infty\) at fixed \(A\), then \(A\to\infty\), proves
\[
                             L^2\log r(P_L)\longrightarrow-\pi^2/2.
\]
Substitution into (3) and reciprocation give (1). For (2), put \(B=m_c(\theta)\) in (1). Then \(\theta\sim1/(eB)\) and \(eB\theta=1+(\pi^2/2)\theta^2+o(\theta^2)\); substituting the leading equivalent on the right gives (2). Equivalently, for the transition infimum bracket the threshold at \(1/(eB)+(\pi^2/2\pm\varepsilon)/(e^3B^3)\) and use monotonicity.
