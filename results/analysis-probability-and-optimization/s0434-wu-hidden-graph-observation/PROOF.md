# The sharp observation horizon for a hidden dense Erdős–Rényi diffusion

Research draft, 18 December 2026; independently checked within the project, not externally refereed. [Wu (2019), Problem 3, printed p. 317](https://pubsonline.informs.org/doi/pdf/10.1287/stsy.2019.0049#page=3) asks for consistent estimation of a fixed edge probability from all labeled diffusion paths on a **fixed** interval. The [fixed-horizon companion](wu-hidden-dense-graph-density-not-estimable.md) gives a negative answer. Here the horizon can grow. No bounded Lipschitz interaction permits consistency throughout a nontrivial interval of probabilities unless \(T_n/\sqrt n\to\infty\), and a specific smooth bounded interaction attains this threshold. The graph is not observed.

## 1. Model and bounds

Use Wu's degree-normalized model (4): \(A\) is symmetric, \(A_{ii}=1\), its strictly upper-triangular entries are independent \(\operatorname{Bernoulli}(p)\), and \(D_i=\sum_j A_{ij}\). For a bounded Lipschitz interaction \(b:\mathbb R^d\times\mathbb R^d\to\mathbb R^d\), the conditional graph drift is \(B_i^G(x)=D_i^{-1}\sum_j A_{ij}b(x_i,x_j)\). The complete-graph drift is \(B_i^*(x)=n^{-1}\sum_j b(x_i,x_j)\). Use independent standard Brownian driving noises and the same initial law in both models, independent of the graph and noises. The initial law may depend on \(n\), but not on \(p\) in the estimation comparison. Write \(P_p^t\) for the annealed full labeled-path law through time \(t\), \(P_G^t\) for the corresponding conditional law, and \(Q^t\) for the complete-graph law. Put \(m=np\) and \(\delta_G=B^G-B^*\).

**Theorem.** Uniformly in the common initial law and in \(n,p\) with \(m\ge1\), there is \(C=C(d,\|b\|_\infty)\) such that for every finite \(T\ge0\),
\[
 D_{\mathrm{KL}}(P_p^T\|Q^T)
 \le \frac{Cn}{m^2}\bigl[T+T^2 e^{CT/m}\bigr].
 \tag{1}
\]
Consequently, for fixed \(p>0\), \(T_n=o(\sqrt n)\) makes the annealed experiment converge in total variation to the complete-graph experiment. If \(T_n/\sqrt n\) does not tend to infinity, there is no estimator consistent at every \(p\) in any nontrivial fixed subinterval of \((0,1)\). Both statements hold for every bounded Lipschitz \(b\), even when \(b\) is known.

Conversely, in dimension two, the single known interaction \(b((u,y),(u',y'))=(0,\tanh u')\), with zero initial state, admits an estimator consistent at every fixed \(p\in(0,1]\) whenever \(T_n/\sqrt n\to\infty\). At \(T_n/\sqrt n\to\gamma\in(0,\infty)\), the same untransformed statistic has an explicit nondegenerate Gaussian limit below. This is an attainable threshold in the model class, not a claim that every interaction is identifiable.

## 2. Entropy feedback for growing horizons

Here are the single-row prior estimates, in the sparse form from the [fluctuation companion, §2](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/probability/wu-degree-normalized-er-sharp-fluctuation-threshold.md#2-the-kl-estimate-sparse-posterior-row-bounds). For any deterministic \(x\), let \(\mu_{p,i}\) be the independent edge prior on the incident star at \(i\), and \(d_i(x)=\mathbb E_{\mu_{p,i}}\delta_{G,i}(x)\). Uniformly in \(x,i\), with \(m\ge1\), we have
\[
 \|d_i(x)\|\le C/m,\qquad
 \log\mathbb E_{\mu_{p,i}}e^{s u\cdot(\delta_{G,i}(x)-d_i(x))}\le Cs^2/m
 \quad (|u|=1,\ s\in\mathbb R).
 \tag{2}
\]
For the mean, the self weight is \(\mathbb E D_i^{-1}=[1-(1-p)^n]/(np)\); conditional on the degree the other neighbors form a uniform subset. For a projected centered row, first trim the degree below \(m/2\). A one-edge change then alters the quotient by \(O(1/m)\), since the numerator is bounded by \(C D_i\). The independent Bernoulli exposures give Doob increments \(a_j(A_{ij}-p)\), with predictable \(|a_j|\le C/m\) and total conditional variance bounded by \(C/m\). Taylor's inequality gives the required log-mgf for \(|s|\le c m\), and boundedness gives it for larger \(|s|\) by increasing \(C\). The trimming error is bounded and zero outside an event of probability at most \(Ce^{-c'm}\). Its centered log-mgf is \(O(s^2/m)\): symmetrize, bound the squared exponential moment of the symmetric error on scale \(m^{-1/2}\), and use the even-moment expansion of the hyperbolic cosine. Cauchy–Schwarz reunites both terms. This proves (2); in particular, in fixed dimension, by a union bound on coordinate tails and the mean bound,
\[
 \sup_{x,i}\mathbb E_{\mu_{p,i}}\exp\{c m\|\delta_{G,i}(x)\|^2\}\le C
 \tag{3}
\]
for a sufficiently small \(c>0\).

Work under the actual joint law of \(G,X\). Let \(\pi_t\) be the posterior of \(G\) given the observations through \(t\) and \(\pi_{i,t}\) its incident-star marginal. For predictable drift statements take the posterior conditional on the observation past just before \(t\). In either case \(X_t\) is known by continuity (at \(t=0\) take the common initial observation). Write \(I_t=I(G;X_{[0,t]})\). The product prior \(\mu_p\), with each independent edge present in exactly two stars, gives
\[
 \sum_i D_{\mathrm{KL}}(\pi_{i,t}\|\mu_{p,i})
 \le 2 D_{\mathrm{KL}}(\pi_t\|\mu_p).
 \tag{4}
\]
Indeed, order all edges and expand the relative entropy of each marginal by the chain rule; conditioning each edge on all earlier edges rather than only its earlier star neighbors can only increase that contribution. Taking expectations in (4) gives an upper bound \(2I_t\), also for the predictable past.

We first apply the entropy variational inequality to the **squared drift**, using (3) at the observed configuration \(X_t\). Thus
\[
 \mathbb E\|\delta_G(X_t)\|^2\le C(n+I_t)/m .
\]
Fixed-graph Girsanov and the relative entropy chain rule yield the exact identity
\[
 I_t+D_{\mathrm{KL}}(P_p^t\|Q^t)
 =\int D_{\mathrm{KL}}(P_G^t\|Q^t)\,\mu_p(dG)
 =\tfrac12\int_0^t\mathbb E\|\delta_G(X_s)\|^2\,ds.
 \tag{5}
\]
The expectation on the right is under the actual joint law, with the same common initial distribution. All drift changes are bounded for fixed \(n\), so the relevant exponential martingales are true martingales on every finite interval. Integral Gronwall now gives \(I_t\le C n(e^{Ct/m}-1)\le C(n/m)t e^{Ct/m}\). In particular, the information feedback time in this argument is of order \(m\), not a constant time from a Lipschitz path comparison.

Next let \(\widehat\delta(t)=\mathbb E[\delta_G(X_t)\mid\mathcal F^X_{t-}]\). Optimizing the entropy dual bound (2) over \(s\) and projections bounds each posterior row's squared displacement from \(d_i(X_t)\) by \(C D_{\mathrm{KL}}(\pi_{i,t}\|\mu_{p,i})/m\). Using (4) and the squared prior mean bounds gives
\[
 \mathbb E\|\widehat\delta(t)\|^2\le C(n/m^2+I_t/m).
 \tag{6}
\]
In the observation filtration, subtracting the integral of the observed drift \(B^*(X_t)+\widehat\delta(t)\) leaves a continuous martingale with bracket \(t\) times the identity: the martingale property follows by conditional expectation, and finite-variation subtraction leaves the Brownian bracket unchanged. It is thus Brownian in that filtration. Applying Girsanov in the observation law gives \(D_{\mathrm{KL}}(P_p^T\|Q^T)=\frac12\int_0^T\mathbb E\|\widehat\delta(t)\|^2\,dt\); equivalently, removing the bounded correction produces the unique complete-graph diffusion with the same initial law. Combining (5)–(6) proves (1).

For \(p\) bounded below and \(T=o(\sqrt n)\), (1) tends to zero, so Pinsker also makes any two fixed \(p\)'s indistinguishable. For \(T=O(\sqrt n)\) it yields a constant bound \(C_0\) uniform on any fixed compact probability interval inside \((0,1)\). If \(T_n/\sqrt n\) does not tend to infinity, work on a bounded-ratio subsequence and choose a fixed packing of \(M>\exp(2[C_0+\log2])\) distinct probabilities in the proposed interval. A uniform index on the packing has information at most \(C_0\) with the observations, by the KL common-reference identity with \(Q^{T_n}\). Fano's inequality gives average index error at least \(1-(C_0+\log2)/\log M>0\). Consistency at each of those finitely many fixed probabilities would give a nearest-packing-point test with average error tending to zero, a contradiction. This critical obstruction concerns consistency on an interval; the stronger two-point indistinguishability statement above is for subcritical horizons.

## 3. A matching smooth model and its statistic at critical scale

For the displayed two-dimensional interaction, the first components \(U_j\) are independent standard Brownian motions. Set
\[
 Z_j=\int_0^T\tanh U_j(s)\,ds,\qquad z_j=Z_j/T,\qquad
 \bar Z=n^{-1}\sum_j Z_j,\qquad H=D^{-1}A-\mathbf1\mathbf1^\top/n,
\]
where \(D\) is the diagonal degree matrix. The second coordinate at time \(T\) equals \(Y(T)=V(T)+D^{-1}AZ\), with second-coordinate Brownian vector \(V\) independent of \(G,U\). Both \(Z\) and \(Y(T)\) are observed. Use
\[
 S_n=T^{-2}\sum_i[(Y_i(T)-\bar Z)^2-T]
 =\|Hz\|^2+\frac2T V(T)^\top Hz
       +T^{-2}\sum_i(V_i(T)^2-T).
 \tag{7}
\]
The \(z_j\)'s are independent centered variables, bounded by one. Their variance \(\sigma_T^2\) converges to \(1/2\). By Brownian scaling and dominated convergence their law tends in bounded moments to \(\int_0^1\operatorname{sgn}(W_s)\,ds\); the zero set has zero Lebesgue measure by Fubini. For \(0<s<t\), the bivariate normal sign covariance is \((2/\pi)\arcsin\sqrt{s/t}\), by the angular sector formula for two Gaussian projections. Integrating over the square gives \((2/\pi)\int_0^1\arcsin\sqrt u\,du=1/2\), using its symmetry under \(u\mapsto1-u\).

At fixed \(p>0\) the binomial tail bound and a union bound give \(\max_i|D_i/(np)-1|=o_{\mathbb P}(1)\). Also \(\|A-p\mathbf1\mathbf1^\top\|_{\mathrm{op}}=O_{\mathbb P}(\sqrt n)\): for each real unit vector the centered quadratic form is a sum of independent upper-triangular terms with Hoeffding squared range sum \(4\sum_{i<j}v_i^2v_j^2\le2\). The deterministic diagonal is \(1-p\); a fixed mesh \(1/4\) unit-sphere net of size at most \(9^n\) and the symmetric quadratic-form norm estimate finish the bound. With \(J=\mathbf1\mathbf1^\top/n\), expand \(H=D^{-1}(A-p\mathbf1\mathbf1^\top)+(pnD^{-1}-I)J\) to obtain \(\|H\|_{\mathrm{op}}=o_{\mathbb P}(1)\). Its Frobenius norm has the exact row formula
\[
 \|H\|_{\mathrm F}^2=\sum_i(1/D_i-1/n)\longrightarrow p^{-1}-1
 \quad\text{in probability}.
\]
Independence and centering of the inputs give
\[
 \mathbb E(\|Hz\|^2\mid G)=\sigma_T^2\|H\|_{\mathrm F}^2,\qquad
 \operatorname{Var}(\|Hz\|^2\mid G)
 \le C\operatorname{tr}[(H^\top H)^2]
 \le C\|H\|_{\mathrm{op}}^2\|H\|_{\mathrm F}^2=o_{\mathbb P}(1).
\]
The variance estimate follows by expanding the quadratic form, using the bounded fourth moments for diagonal terms and the vanishing cross terms with an unpaired index. Conditional Chebyshev, with its bound capped by one, yields convergence of the first term of (7) to \((p^{-1}-1)/2\) when \(T\to\infty\). The second term vanishes in probability since its conditional variance given \(G,z\) is \(4\|Hz\|^2/T\). The third is \((\sqrt n/T)n^{-1/2}\sum_i(N_i^2-1)\) for independent standard normals. Therefore
\[
 \widehat p_n=(1+2[S_n]_+)^{-1}\ \xrightarrow{\mathbb P}\ p
 \quad\text{if }T_n/\sqrt n\to\infty,\qquad
 S_n\ \Longrightarrow\ N\!\left((p^{-1}-1)/2,\,2/\gamma^2\right)
 \quad\text{if } T_n/\sqrt n\to\gamma\in(0,\infty).
\]
The Gaussian limit is for this statistic; no critical asymptotic sufficiency or exact pairwise testing experiment is asserted.

## 4. Nearby models and scope

The square-root observation scale already appears in other network inference models. [Delattre–Fournier, *Statistical inference versus mean field limit for Hawkes processes*](https://arxiv.org/abs/1507.02887) study a hidden random network with point-process observations. [Chevallier–Löcherbach–Ost, *Inferring the dependence graph density of binary graphical models in high dimension*](https://doi.org/10.1214/25-AOS2592), [author version](https://arxiv.org/pdf/2406.07066), use binary observations and a different network and transition normalization; their Theorem 2.1 includes a \(\sqrt N/T\)-type estimation term. Those models do not supply the above full-path information obstruction for undirected, random-degree-normalized Brownian interactions. The fixed-time negative answer is the direct response to Wu's Problem 3; the growing-time threshold is a same-model extension. No claim about Wu's Problem 2.
