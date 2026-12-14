# A stability estimate for the symmetrized Gaussian transport inequality

This supporting manuscript supplies the specified estimates used by the ranked proofs; it is not a separate ranked contribution.

Proposed proof, archived source of the supporting estimates.

## 1. Result

Let \(\gamma\) be standard Gaussian probability on \(\mathbb R^n\), \(D\) relative entropy, \(W_2\) the quadratic Wasserstein distance and \(C_P\) the constant in \({\rm Var}(f)\le C_P\int|\nabla f|^2\). Write
\[
 \mathfrak d(\mu,\nu)=
   2D(\mu\Vert\gamma)+2D(\nu\Vert\gamma)-W_2^2(\mu,\nu).
\]
The sharp symmetrized Talagrand inequality of Fathi says \(\mathfrak d\ge0\) when \(\mu\) is centered. We use the time-reversal argument of [Courtade–Fathi–Mikulincer (2024), Lemmas 2 and 4 and the proof of Theorem 1](https://doi.org/10.5802/crmath.681). Our point is to retain and bound a conditional variance in that proof. The Föllmer process and spectral-gap method of [Eldan–Mikulincer, *Stability of the Shannon–Stam inequality via the Föllmer process*, especially Lemmas 3–4](https://arxiv.org/pdf/1903.07140#page=12) are also relevant; we apply Poincaré after subtracting a linear field.

**Theorem.** If \(\mu\) is isotropic log-concave (mean zero, covariance identity), then for every probability \(\nu\) with finite second moment and finite entropy relative to \(\gamma\),
\[
              D(\mu\Vert\gamma)
                 \le C\, C_P(\mu)\,\mathfrak d(\mu,\nu)
 \tag{1}
\]
with a universal \(C\). Only one measure is required to be log-concave. Isotropy removes the freedom of mutually inverse Gaussian covariances.

**Corollary.** Let \(K\) be a convex body with centroid zero and scalar covariance, \(K^\circ\) its polar, and \(U_K\) the angular distribution of a uniform point of \(K\). For spherical probability \(\sigma\) and \(\kappa_n=|B_2^n|\),
\[
 D(U_K\Vert\sigma)
    \le C\log(en)\log\frac{\kappa_n^2}{|K|\,|K^\circ|}.
 \tag{2}
\]
Thus the squared total variation distance between the uniform laws on \(K\) and its equal-volume centered ball is also at most the right side. The stated logarithmic loss uses only [Klartag (2023), Theorem 1.2 and (1.4)](https://arxiv.org/pdf/2303.14938#page=3). For comparison, [Böröczky’s stability theorem](https://www.renyi.hu/~carlos/BSstab.pdf) controls Banach–Mazur distance with dimension-dependent bounds, not this angular entropy. The logarithmic loss here can be replaced, up to absolute factors, by the Poincaré constant of the isotropically scaled gauge Gaussian specified in §5.

## 2. The forward representation

We include the relevant stochastic details to specify the realization of the optimal forward martingale. Let \(f=d\mu/d\gamma\), and tilt the law of the coordinate Brownian path \(X\) by \(f(X_1)\). Under the tilted law, \(X_1\sim\mu\) and the conditional path given \(X_1\) is a Brownian bridge. Write \(P_s\) for Gaussian convolution at variance \(s\), and for \(0<t<1\) put
\[
 v_t(x)=\nabla\log P_{1-t} f(x),\qquad
 B_t=X_t-\int_0^t v_s(X_s)\,ds,\qquad
 F_t=I+(1-t)\nabla v_t(X_t).
\]
Under the tilted law \(B\) is Brownian, by the density martingale \(P_{1-t} f(X_t)\) and Girsanov's theorem. The conditional law of \(X_1\) given the path up to time \(t\) is proportional to
\[
       \exp\!\left(\frac{\langle X_t,y\rangle}{1-t}
                        -\frac{t|y|^2}{2(1-t)}\right)d\mu(y).
\]
In particular its mean is \(X_t+(1-t)v_t(X_t)\), and its covariance is \((1-t)F_t\), by differentiation of the Gaussian convolution. By log-concavity and the usual Brascamp–Lieb covariance bound for a \(t/(1-t)\)-strongly log-concave probability,
\[
                              0\le F_t\le I/t .
 \tag{3}
\]
The same bound applies for every spatial argument of \(v_t\).

The filtrations of \(B\) and \(X\) agree before time 1: on compact subintervals of \((0,1)\) the drift is Lipschitz by (3), and near \((0,0)\) it is locally Lipschitz uniformly down to time 0 by the displayed conditional density and the exponential tails of \(\mu\). Thus solve the additive-noise integral equation first locally up to exit and then on compact time intervals. All identities below can be taken on a standard Brownian space. The matrix norms are Hilbert–Schmidt. The backward heat equation gives
\[
 \begin{split}
 d v_t(X_t)&=\nabla v_t(X_t)\,dB_t,\\
 d F_t&=dM_t+\frac{F_t(I-F_t)}{1-t}\,dt,
 \end{split}
 \tag{4}
\]
where \(M\) is a matrix martingale on each compact time interval inside \((0,1)\). Indeed \(\partial_t v_t+\frac12\Delta v_t+(\nabla v_t)v_t=0\), so the drift of \(\nabla v_t(X_t)\) is \(-(\nabla v_t)^2\); the local martingale part in (4) is a true martingale on such intervals by (3). The first line is a true martingale on each \([0,b]\), \(b<1\), as \(v_t(X_t)=(\mathbb E[X_1|\mathcal F_t]-X_t)/(1-t)\) is bounded in maximal \(L^2\) there by the bridge representation and Doob's inequality. It starts at zero.

In consequence,
\[
   X_1=\int_0^1 F_t\,dB_t,\qquad
   2D(\mu\Vert\gamma)
    =\int_0^1\mathbb E|v_t(X_t)|^2\,dt
    =\int_0^1\frac{\mathbb E\|F_t-I\|^2}{1-t}\,dt .
 \tag{5}
\]
The first formula follows by differentiating the conditional mean above and taking its \(L^2\) limit. For the entropy formula, Itô applied to the log of the density martingale under the tilted law gives drift \(\frac12|v_t(X_t)|^2\). Its expected terminal log is \(D(\mu\Vert\gamma)\): equivalently under the original law the expected density times log density converges by conditional Jensen and uniform integrability, since \(f\log f\) is integrable. The final equality follows by (4), Itô isometry and Tonelli.

## 3. The reversal remainder

Translation of \(\nu\) to its barycenter-zero version preserves \(\mathfrak d\) because \(\mu\) is centered; suppose \(\nu\) centered. Write \(\mathcal F_s\) for the forward Brownian filtration and \(\mathcal G_s\) for the independent increments after \(s\), i.e. the sigma field generated by \(B_r-B_s\) for \(s\le r\le1\). Put \(\widehat B_t=B_1-B_{1-t}\), and let \(G\) be the martingale representation integrand of \(X_1\) for \(\widehat B\), so \(X_1=\int_0^1 G_t\,d\widehat B_t\). For \(0\le s\le1\) put
\[
 U_s=\int_s^1 (F_t-I)\,dB_t .
\]
Since \(\mathbb E[U_s|\mathcal G_s]=\int_0^{1-s}(G_t-I)\,d\widehat B_t\), orthogonal projection gives the exact remainder
\[
 \begin{split}
 R_s&:=\int_s^1\mathbb E\|F_t-I\|^2\,dt
                 -\int_0^{1-s}\mathbb E\|G_t-I\|^2\,dt\\
    &=\mathbb E|U_s-\mathbb E[U_s|\mathcal G_s]|^2\\
    &\ge\int_s^1\mathbb E\|\mathbb E[F_t|\mathcal F_s]-\mathbb E F_t\|^2\,dt .
 \end{split}
 \tag{6}
\]
To see the last inequality, the conditional expectation of the forward integral given \(\mathcal G_s\) replaces the integrand at \(t\ge s\) by its conditional expectation given the increments from \(s\) to \(t\). This follows first for elementary predictable processes by independence of the increments beyond \(t\), then by \(L^2\) approximation. Apply Itô isometry to the difference. Projecting this difference of **integrands** onto \(\mathcal F_s\) gives the right-hand integrand in (6) since the increments from \(s\) to \(t\) are independent of \(\mathcal F_s\).

For completeness, take any reversed adapted process \(H\) with \(\int_0^1 H_t\,d\widehat B_t\sim\nu\). This coupling and weighted Cauchy–Schwarz bound the squared transport cost by
\[
 W_2^2(\mu,\nu)\le
     \int_0^1\frac{\mathbb E\|G_t-I\|^2}{t}\,dt
       +\int_0^1\frac{\mathbb E\|H_t-I\|^2}{1-t}\,dt.
\]
The infimum of the second integral is \(2D(\nu\Vert\gamma)\) by [Courtade–Fathi–Mikulincer, Lemma 2](https://doi.org/10.5802/crmath.681). The first integral equals \(2D(\mu\Vert\gamma)-\int_0^1 R_s(1-s)^{-2}\,ds\): write the weight \(1/t=1+\int_0^{1-t}(1-s)^{-2}\,ds\) for \(G\), use \(1/(1-t)=1+\int_0^t(1-s)^{-2}\,ds\) for \(F\), and note equality of the unweighted integrals by Itô isometry. Tonelli on the nonnegative terms, (5) and \(R_s\ge0\) justify finiteness. We obtain
\[
                    \mathfrak d(\mu,\nu)\ge\int_0^1\frac{R_s}{(1-s)^2}\,ds .
 \tag{7}
\]

## 4. Lower bound on the remainder

Let \(P=C_P(\mu)\ge1\), \(a_t=\mathbb E\|F_t-\mathbb E F_t\|^2\), and
\[
                        A=\int_{1/2}^1\frac{a_t}{1-t}\,dt .
\]
This is finite by (5). First we claim
\[
                         2D(\mu\Vert\gamma)\le C P A .
 \tag{8}
\]
In fact \(X_t\) has the law of \(tX_1+\sqrt{t(1-t)}\,Z\), \(Z\) independent standard Gaussian, by the bridge construction. Its covariance is \(tI\) and its Poincaré constant is at most \(t^2P+t(1-t)\le tP\) by tensorization. Also
\(\mathbb E[v_t(X_t)X_t^t]=0\) by the conditional mean formula and \(\mathbb E[X_1 X_t^t]=tI\) (superscript \(t\) here denotes transpose). Subtract the linear part \(L_t X_t\), where \(L_t=\mathbb E\nabla v_t(X_t)\). The two terms are orthogonal in \(L^2\); applying Poincaré componentwise gives
\[
      \mathbb E|v_t(X_t)|^2+t\|L_t\|^2
          \le \frac{tP}{(1-t)^2}a_t .
 \tag{9}
\]
In particular \(\mathbb E\|F_t-I\|^2\le(1+P)a_t\). The mean square of the drift \(v_t(X_t)\) is nondecreasing, so averaging (9) over \(1/2\le t\le3/4\) bounds its value at \(1/2\) by \(C P A\). This controls the first half of the entropy integral in (5), and the bound on \(F_t-I\) controls the second half using the last integral there. More explicitly, the part \(\int_0^{1/2}\mathbb E\|F_t-I\|^2/(1-t)\,dt\) is at most \(\mathbb E|v_{1/2}(X_{1/2})|^2\) by isometry. This proves (8).

Next, for \(1/2\le s\le t<1\), write \(\underline F_t=F_t-\mathbb E F_t\). The function \(\Psi(Q)=Q(I-Q)\) is 5-Lipschitz in Hilbert–Schmidt norm on \(0\le Q\le2I\), since the operator norms are bounded by 2. By (3)–(4),
\[
    \|\mathbb E[\underline F_t|\mathcal F_s]-\underline F_s\|_{L^2}
            \le5\int_s^t\frac{\sqrt{a_r}}{1-r}\,dr .
 \tag{10}
\]
Here we centered the drift itself, whose variance is at most \(25a_r\) by comparison with \(\Psi(\mathbb E F_r)\). Let \(\eta=1/64,\ b_s=s+\eta(1-s)\) and \(l=-\log(1-\eta)\). For \(s\le t\le b_s\), by Cauchy–Schwarz (10) implies
\[
   \|\mathbb E[\underline F_t|\mathcal F_s]\|_{L^2}^2
         \ge \tfrac12 a_s-25l\int_s^{b_s}\frac{a_r}{1-r}\,dr .
\]
Use just these \(s,t\) in (6)–(7). Integrating \(t\), and then reversing the order for the error, yields
\[
 \mathfrak d(\mu,\nu)
   \ge \frac{\eta}{2}A-25\eta l^2 A
   \ge\frac{\eta}{4}A.
\]
Indeed each \(r\) is covered by \(s\) with \((r-\eta)/(1-\eta)\le s\le r\), of \(ds/(1-s)\)-measure at most \(l\). Together with (8) this proves (1).

## 5. Volume-product stability

Rescale \(K\) homothetically so the gauge Gaussian \(\mu(dx)=e^{-F(x)}dx/Z_F\), \(F(x)=\|x\|_K^2/2\), is isotropic. This is possible by polar integration: the angular distribution is \(U_K\) and covariance is \(n+2\) times that of the uniform law on \(K\) in this scale. The gauge may be nonsymmetric. The Legendre dual \(F^*(y)=\|y\|_{K^\circ}^2/2\) defines \(\nu(dy)=e^{-F^*(y)}dy/Z_{F^*}\). Both laws have finite entropy and second moments; \(\mu\) is log-concave. Radial integration gives \(Z_F=(2\pi)^{n/2}|K|/\kappa_n\) and the corresponding polar formula. For any coupling, \(F(x)+F^*(y)\ge x\cdot y\), so
\[
        \mathfrak d(\mu,\nu)
                   \le 2\log\frac{(2\pi)^n}{Z_F Z_{F^*}}
                   =2\log\frac{\kappa_n^2}{|K||K^\circ|}.
\]
Indeed expand both entropies and subtract the squared coupling cost, then take the supremum over couplings. Relative entropy decreases under the direction map; hence (1) and the cited logarithmic Poincaré bound give (2). Finally \(dU_K/d\sigma=\rho_K^n/\int\rho_K^n\,d\sigma\). Polar integration identifies \(\|U_K-\sigma\|_{\rm TV}\) with the uniform-law total variation distance in the corollary, so use Pinsker's inequality.

### Affine form

The deficit is invariant under the dual change \((\mu,\nu)\mapsto(T_\#\mu,(T^{-t})_\#\nu)\) for any invertible \(T\). Indeed, its expansion uses the sum of differential entropies, whose logarithmic determinant terms cancel, and the supremum of \(\mathbb E\langle X,Y\rangle\) over couplings, which the dual change preserves. Thus a centered full-dimensional log-concave \(\mu\) with covariance \(\Sigma\) satisfies the same estimate with \(D(\mu\Vert N(0,\Sigma))\) on the left and the Poincaré constant of the whitened law \((\Sigma^{-1/2})_\#\mu\) on the right, with the original deficit \(\mathfrak d(\mu,\nu)\).
