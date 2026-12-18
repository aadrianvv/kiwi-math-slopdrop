# Absolute continuity of conductance for every transient Galton–Watson bias

Independently checked companion to [the unbiased conductance theorem](lyons-pemantle-peres-galton-watson-conductance-density.md). The older question of Lyons–Pemantle–Peres concerns unit conductances; the companion resolves it and gives sharper unbiased density bounds. This note treats bias, not those \(L^p\) refinements.

**Theorem.** Let \(T\) have a nonconstant Galton–Watson offspring law of finite mean \(m>1\). Give the edge from level \(j\) to level \(j+1\) conductance \(\lambda^{-j}\), where \(0<\lambda<m\). Conditional on survival, the effective conductance \(C_\lambda\) to infinity, its reciprocal, and \(X=C_\lambda/(\lambda+C_\lambda)\) have absolutely continuous distributions. No uniformity as \(\lambda\) reaches the recurrence threshold or as \(\lambda\downarrow0\) is asserted.

## 1. Recursion and a Fourier-decaying stationary law

Remove finite branches by the same flow argument as in the unbiased proof. On survival the skeleton has nonconstant offspring \(N\ge1\) and mean \(m\), by independent binomial thinning conditioned on at least one survivor. The usual biased-walk network identification and the transience theorem for \(0<\lambda<m\) give \(0<C_\lambda<\infty\) almost surely; see [Lyons–Pemantle–Peres, *Biased random walks on Galton–Watson trees* (1996), Introduction](https://rdlyons.pages.iu.edu/pdf/biased7.pdf#page=2). Finiteness also follows from finite root degree. In parallel branches the first edge has unit conductance and the subtree after it has its intrinsic conductance divided by \(\lambda\), so
\[
 C_\lambda\stackrel d=\sum_{i=1}^{N}X_i,\qquad
 X\stackrel d=F_\lambda\!\left(\sum_{i=1}^{N}X_i\right),
 \qquad F_\lambda(s)=\frac{s}{\lambda+s},
\]
with iid \(X_i\) independent of \(N\). Write \(\mu=\mathcal L(X)\), supported on \([0,1]\). It is nonconstant: if its positive value were almost surely \(x\), strict monotonicity of \(F_\lambda\) would force \(N\) constant.

For \(S=\sum_{i=2}^{N}X_i\) independent of \(X_1\), the map \(x\mapsto F_\lambda(x+S)\) is induced in the affine chart of \(\mathbb P^1(\mathbb R)\) by the matrix
\[
   A_s=\lambda^{-1/2}\begin{pmatrix}1&s\\1&\lambda+s\end{pmatrix}.
\]
Thus \(\mu\) is stationary for this matrix law. As in the unbiased argument, \(S\) is nonconstant by conditioning on any positive-probability \(N=k\ge2\), and \(\|A_S\|+\|A_S^{-1}\|\le C_\lambda(1+N)\) (the constant depends on the fixed bias). For two distinct support values \(s,s'\), \(A_s^{-1}A_{s'}\) is the upper unipotent of parameter \(s'-s\). Its powers are Zariski dense in the full one-parameter upper group. Conjugation by \(A_s\) gives a second unipotent group fixing a different projective line (the first column has two equal nonzero entries); the two Lie generators and their commutator span \(\mathfrak{sl}_2\). This verifies the Zariski and moment hypotheses of [Li, Ann. Sci. Éc. Norm. Supér. (2022), Theorem 1.5](https://arxiv.org/pdf/1811.06484#page=4).

In the chart, Li's result supplies constants \(\beta>0\) and power decay of \(\int e^{i\xi H(x)}\,d\mu(x)\) for smooth phases \(H\) on a neighborhood of \([0,1]\) whose derivatives are bounded away from zero there. We use it only in compact, uniformly bounded \(C^2\) families of such phases. To see the uniformity, choose a fixed smooth amplitude equal to one on the support and supported in a slightly larger common compact coordinate interval; smoothly extend the phases globally using a fixed cutoff equal to one there. Their global \(C^2\) bounds and common nonzero derivative on the amplitude support imply the exact bounds at all sufficiently large frequencies in Li's statement. On \([0,1]\) the affine coordinate itself satisfies these requirements, so \(|\widehat\mu(\xi)|\le C(1+|\xi|)^{-\beta}\).

## 2. A finite regular prefix has an absolutely continuous law

Fix an offspring value \(k\ge2\) of positive probability. Let \(\mu_j\) be the conditional law of \(X\) when the first \(j\) generations of vertices (levels \(0,\ldots,j-1\)) each have exactly \(k\) children, so \(\mu_0=\mu\). This event has strictly positive probability for each finite \(j\). Values at level \(j\) then have independent law \(\mu\), and
\[
                    \mu_{j+1}=(F_\lambda)_\#(\mu_j^{*k}).
\]
Each \(\mu_j\) has Fourier decay with the **same positive power** \(\beta\), with a constant allowed to depend on \(j\). Indeed, in this finite depth-\(j\) network condition on all but one of the \(k^j\) leaf values \(X\). The root value then depends on that remaining \(X\) by a composition of \(j\) maps \(x\mapsto F_\lambda(x+s_i)\), with \(s_i\in[0,k-1]\) determined by the other leaves. For fixed \(j\), these compositions form a uniformly bounded smooth family on a sufficiently small common open neighborhood of \([0,1]\). On \([0,1]\) the derivative is bounded below by the \(j\)-th power of \(\lambda/(\lambda+k)^2>0\). By compactness of the parameter cube the same holds with a smaller bound on a common larger interval. The fixed-exponent Li phase bound therefore holds uniformly over the conditioning, and averaging proves the assertion.

We can now raise the energy across generations without any constraint on the unary probability. For \(0<s<1\), finite \(s\)-energy is equivalent to finiteness of \(\int |\widehat\sigma(\xi)|^2|\xi|^{s-1}d\xi\) for the corresponding probability measure \(\sigma\). Initially \(\mu_0\) has finite \(s\)-energy for \(0<s<\min(1,2\beta)\). If \(\mu_j\) has finite \(s\)-energy, then \(\mu_j^{*k}\) has finite \(s'\)-energy for \(s'\le s+2\beta,\ s'<1\): at high frequencies two convolution factors supply the old energy and at least two more powers of the characteristic function, giving the extra decay; at low frequencies the weight is integrable. The derivative of \(F_\lambda\) is bounded away from zero on \([0,k]\), so its pushforward preserves finiteness of this energy by the inverse-Lipschitz comparison in the double-integral definition. Increase the exponent by positive steps of size at most \(\beta\) until \(s+2\beta\ge1\) for some \(s<1\). At the next step \(\widehat{\mu_j^{*k}}\) is square integrable by the same calculation with weight one at high frequencies and the bounded characteristic function at low frequencies. Plancherel and the smooth injective change \(F_\lambda\) then give an absolutely continuous \(\mu_{j+1}\) (indeed with a square-integrable density on this event).

## 3. All singular mass vanishes

Let \(q\) be the mass of the singular component of \(\mu\) relative to Lebesgue measure. By the positive-probability prefix event just exhibited, \(q<1\). For any \(k'\ge1\), the singular mass of \(\mu^{*k'}\) is at most \(q^{k'}\), because a convolution with at least one absolutely continuous factor is absolutely continuous. The increasing \(F_\lambda\) has positive derivative on \([0,k']\) and preserves absolute continuity there. Applying the unconditional recursive identity gives \(q\le\mathbb E q^N\). Since \(N\ge1\) and \(\Pr(N\ge2)>0\), this is impossible for \(0<q<1\). Thus \(q=0\), and the other two distributions are absolutely continuous by the smooth changes of variables on \((0,1)\).

This conditioning method avoids a moment loss from the possible exponential derivative distortions of a long unary prefix at a nonunit bias. It does not claim that the sharp unit-bias \(L^p\) statements survive arbitrary bias. Targeted searches on \(\lambda\)-biased Galton–Watson conductance and its distribution located related transience and harmonic-measure results, but no earlier matching absolute-continuity statement. The related unit-bias Perlin case (bounded offspring and no unary vertices) is credited in the separate unbiased manuscript.
