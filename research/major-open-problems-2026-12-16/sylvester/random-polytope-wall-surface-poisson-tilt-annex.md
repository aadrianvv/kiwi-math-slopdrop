# Finite-size crossover and exact above-endpoint moments for uniform Poisson wall sampling

Use the notation of the [three-dimensional endpoint](random-polytope-wall-surface-poisson-critical.md) and its [exact small-hull prefactor](random-polytope-wall-surface-poisson-critical-prefactor.md). In particular \(\theta_0=2/A\), \(X_n=n(A/2-V_2(Q_n))\), \(A\) is the surface area of the full-dimensional sampling polytope, \(J_n\) is the Poisson sample size, and \(\sigma=\sum_H (\mathcal H^2(H)/A)^2\). For \(\theta\ge\theta_0,\ 0\le z\le1\), set
\[
 a+b=1,\quad ab=\frac{2z}{\theta A-z},\qquad
 C(\theta,z)=\frac{z^2}{2}\left[(1-\sigma)+
              \frac{\sigma}{[\Gamma(2-a)\Gamma(2-b)]^2}\right].
 \tag{1}
\]
The expression is symmetric in the roots and continuous on this domain; at \(z=0\) it gives zero.

**Corollaries in dimension three.**
1. For every fixed \(\theta>\theta_0\),
\[
 n^{-2} e^{-n(\theta A/2-1)}
     \mathbb E[e^{\theta X_n}z^{J_n}]\longrightarrow C(\theta,z)
                    \quad (0\le z\le1).                       \tag{2}
\]
In particular this is an equivalent with a strictly positive explicit prefactor at \(z=1\).
2. At \(\theta_n=\theta_0+u(\log n)/n\) with fixed \(u\in\mathbb R\),
\[
 \frac{\log\mathbb E e^{\theta_n X_n}}{\log n}
         \longrightarrow \max\{\Lambda_K(\theta_0),\,2+uA/2\}. \tag{3}
\]
If \(2+uA/2>\Lambda_K(\theta_0)\), the entire moment is asymptotic to \(C(\theta_0,1)n^{2+uA/2}\). For every fixed \(0\le z<1\), regardless of strict dominance,
\[
 n^{-(2+uA/2)}
             \mathbb E[e^{\theta_n X_n}z^{J_n}]
                            \longrightarrow C(\theta_0,z).   \tag{4}
\]
At exact equality of the two pressure contributions, we do not assert a full prefactor at \(z=1\).
3. Under the normalized probability tilt \(e^{\theta X_n}\) for fixed \(\theta>\theta_0\), sample size converges in law with probability generating function \(C(\theta,z)/C(\theta,1)\). Under \(\theta_n\) in the strict rare-dominant case of part 2, the limit instead has generating function \(C(\theta_0,z)/C(\theta_0,1)\), including the exact critical case \(u=0\) when \(\Lambda_K(\theta_0)<2\). On the strictly ideal-dominant side of (3) the tilted sample size diverges in probability. This does not claim uniform integrability of its positive exponential moments.

**Proof.** In the small hull sector \(V_2\le\delta\), hold \(nV_2\le T\) first. Use exactly the unique farthest-pair Mecke decomposition and dominated strip scaling of the prefactor theorem. For fixed \(\theta\ge\theta_0\), divide by \(e^{n(\theta A/2-1)}\); the residual tilt on same-facet pairs is \(e^{-\theta A |B|}\) in the unit-width strip. The extra weight \(z^{J_n}\) gives \(z^2\) for the anchors, \(z\) per remaining point. Different-facet pairs retain just the empty term. Splitting the strip into its upper and lower hulls as before, integrating out the interior points gives \(e^{z|f|}\) in each half, so its ordered hull vertex integral has weight \(z^k e^{-(\theta A-z)|f|}\). The slope-jump integral from the prefactor paper replaces its \(2^k\) by \([2z/(\theta A-z)]^k\). The identical Volterra/Green determinant argument gives the unit-argument hypergeometric value \(1/[\Gamma(2-a)\Gamma(2-b)]\) in each half. The uniform bin-tail estimates at \(\theta_0\) still dominate because \(z\le1,\theta\ge\theta_0\). This proves the \(C(\theta,z)\) limit in the small hull sector, including the critical size law conditional on that sector. For fixed \(\theta>\theta_0\), after removing \(e^{n(\theta A/2-1)}\), the complement \(V_2>\delta\) is bounded by the critical moment times \(e^{-n(\theta-\theta_0)\delta}\). The critical moment grows only polynomially by the endpoint theorem, proving (2).

Now write \(e^{\theta_nX_n}=e^{\theta_0 X_n} n^{uA/2}e^{-u(\log n)V_2}\). The last factor tends uniformly to 1 on \(nV_2\le T\). On a bin \(s\le V_2<(1+\eta)s\) it is at most \(\exp[|u|(1+\eta)(\log n)s]\), which can be absorbed in half the exponential decay \(e^{-\gamma ns}\) of the critical bin bound for all sufficiently large \(n\). Thus the small hull sector is asymptotic to \(C(\theta_0,z)n^{2+uA/2}\) for \(z>0\), with the corresponding zero normalized limit at \(z=0\). On the middle macroscopic sector of the endpoint proof the perturbation contributes at most \(e^{O(\log n)}\), so that sector remains exponentially negligible. In the near-full regime use the cutoff \(T_n=(\log n)^2\) in the score \(X_n\). Below it the moment ratio due to changing the parameter from \(\theta_0\) to \(\theta_n\) is \(1+o(1)\) uniformly; above it the same strict near-full tail slope \(\theta_1>\theta_0\) makes the contribution superpolynomially small. Thus at \(z=1\) the near-full moment equals \(n^{\Lambda_K(\theta_0)+o(1)}\). This proves (3) and its strict rare-side equivalent.

For \(0<z<1\), the Poisson generating identity changes the residual compensated expectation \(e^n\mathbb E[z^{J_n}e^{-\theta_n nV_2};V_2>\delta]\) to \(e^{zn}\mathbb E_{zn}[e^{-\theta_n nV_2};V_2>\delta]\). Since \(\theta_n-\theta_0z\) stays bounded below by a strictly positive constant, this is at most \(e^{-(\theta_n-\theta_0z)n\delta}\) times the critical moment with Poisson intensity \(zn\), hence exponentially small. At \(z=0\) only the empty sample remains. This proves (4). In the strict rare regime (2) or (4) yield the asserted normalized generating functions. They are continuous at 1 and nonnegative-coefficient probability generating functions by the strip expansion. The standard tightness bound \((1-z^{k+1})\Pr(J_n>k)\le1-\mathbb E z^{J_n}\) and uniqueness of the generating function imply convergence in law. On the strict ideal side, (3)–(4) give that the tilted \(\mathbb E z^{J_n}\to0\) for every \(0<z<1\), so \(\Pr(J_n\le k)\le z^{-k}\mathbb E z^{J_n}\to0\) for every fixed \(k\). \(\square\)

**Conditional higher-dimensional comparison.** In dimension \(d\ge4\), take \(M=(\log n)^{d-2}\), \(\theta_n=\theta_0+uM/n\) and \(Z_n^{\rm cut}=\mathbb E[e^{\theta_0X_n};X_n\le M^2]\). The same perturbation proof applied to the [dimension-free critical sector](random-polytope-wall-surface-poisson-critical-all-d.md) gives
\[
 M^{-1}\log\mathbb E e^{\theta_nX_n}
      =\max\{M^{-1}\log Z_n^{\rm cut},\,uA/2\}+o(1).
\]
Here the rare contribution is \(e^{uAM/2}\Theta(n^{d-1})\), and \(\log n=o(M)\). No existence or value of the higher-dimensional truncated pressure, no higher-dimensional prefactor, and no fixed-size endpoint are asserted.