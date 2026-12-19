# Superdiffusive closed bridges on fixed Cayley graphs

For every \(d\ge2\) and every nontrivial finite lamp group \(F\), let \(X\) be simple random walk on the switch–walk–switch Cayley graph of \(F\wr\mathbb Z^d\), started at its identity \(e\). Let \(|\cdot|\) be distance in that graph and put \(\alpha=d/(d+2)\). For every fixed \(0<\delta<1/2\), there are \(c,C,\kappa>0\) such that at all sufficiently large **even** lengths \(N\),
\[
 \Pr_e\!\left(
   cN^\alpha\le \min_{\delta N\le j\le(1-\delta)N}|X_j|
     \ \text{and}\ 
   \max_{0\le j\le N}|X_j|\le CN^\alpha
       \ \middle|\ X_N=e\right)\ \ge\ 1-e^{-\kappa N^\alpha}.
 \tag{1}
\]
Thus for \(d\ge3\) the bridge is superdiffusive even at its midpoint, and its maximum is not \(O_{\Pr}(\sqrt N(\log N)^q)\) for any fixed \(q\). These are single fixed simple vertex-transitive graphs, not graphs depending on the bridge length. The power can approach one across the family as \(d\) grows.

This answers the **at-most-diffusive-displacement** question in [Benjamini–Izkovsky–Kesten, Open Problem 4, arXiv v1 May 2006 / EJP 2007, p. 8](https://arxiv.org/pdf/math/0605050#page=8). It is distinct from their pointwise comparison to open walks and from their suggested point-mass Gaussian bound, which (1) does not address. BIK themselves describe the finite-lamp range tilt and upper-bound the projected range [pp. 9–10](https://arxiv.org/pdf/math/0605050#page=9). [Erschler (2006), §7, Theorem 3](https://link.springer.com/content/pdf/10.1007/s00440-005-0495-7.pdf#page=22) treats this switch–walk–switch model over \(\mathbb Z\), obtaining the smaller order \(n^{1/3}\) for the expected bridge midpoint, and already uses the squared midpoint heat kernel. The input below is the classical Donsker–Varadhan range Laplace asymptotic. The new consequence uses its strict two-time exponent loss together with the exponential Cayley ball bound, avoiding a separate overlap analysis of the two projected half-ranges. Targeted searches did not locate this higher-dimensional displacement conclusion.

## 1. The simple Cayley walk and its projected weight

Write \(Q=|F|\ge2\), \(a=\log Q\). Use as generators all \(q_1^{(0)}t_vq_2^{(0)}\), where \(q_1,q_2\in F\), \(q_i^{(0)}\) denotes the lamp element at position zero, \(t_v\) is translation by \(v\), and \(v\in\{\pm e_1,\ldots,\pm e_d\}\). The elements are distinct: the displacement identifies \(v\), and the ordered lamp values at the different sites \(0,v\) identify \(q_1,q_2\). The set is inverse-closed since \((q_1^{(0)}t_vq_2^{(0)})^{-1}=(q_2^{-1})^{(0)}t_{-v}(q_1^{-1})^{(0)}\). It generates, since it includes ordinary moves and a pure switch can be realized by a switch–move followed by the reverse ordinary move. There are no loops or multiple edges, and each of the \(2dQ^2\) choices is equally likely.

For each step the two independent uniform switches occur at the departure and arrival sites of the base simple walk \(Y\) on \(\mathbb Z^d\). Conditional on any base path of length \(N\ge1\), the final lamp values are mutually independent uniform elements of \(F\) at all sites in its range \(V_N=|\{Y_0,\dots,Y_N\}|\): each visited site receives at least one switch, including the root and terminal site, and products at different sites use disjoint independent switches. This is valid for nonabelian \(F\) as well. If \(u_N=\Pr_e(X_N=e)\), then
\[
 u_N=W_N(a),\qquad W_N(t)=\mathbb E_0[e^{-tV_N};Y_N=0]\quad(t>0).
 \tag{2}
\]
In particular the projected bridge law is exactly the tilted pinned base path law in (2), divided by \(W_N(a)\).

## 2. Matching logarithmic asymptotics even with the pinned endpoint

Let \(B\subset\mathbb R^d\) be the Euclidean ball of volume one, and let \(\lambda_1\) be its bottom Dirichlet eigenvalue for \(-\Delta/(2d)\). For \(t>0\) put
\[
 \chi(t)=\min_{b>0}\{tb^d+\lambda_1b^{-2}\}
        =\frac{d+2}{2}\,t^{2/(d+2)}
                     \left(\frac{2\lambda_1}{d}\right)^{d/(d+2)} .
\]
The unconstrained discrete-time asymptotic
\(\log\mathbb E_0[e^{-tV_N}]=-(\chi(t)+o(1))N^\alpha\) is [Donsker–Varadhan (1979)](https://onlinelibrary.wiley.com/doi/10.1002/cpa.3160320602) in the normalization stated explicitly by [Ding–Fukushima–Sun–Xu, (1.5), p. 3](https://arxiv.org/pdf/1806.08319#page=3). It gives the upper bound for \(W_N(t)\). Here the matching lower bound must also force return.

Let \(D_N=(bN^{1/(d+2)}B)\cap\mathbb Z^d\), so \(|D_N|=(b^d+o(1))N^\alpha\). Let \(K_N\) denote the symmetric transition matrix of the base walk killed outside \(D_N\), with top eigenvalue \(\mu_N\). When tested on a smooth compactly supported approximation \(\varphi\) to the ground state of \(B\), sampled at \(x/(bN^{1/(d+2)})\), the discrete Rayleigh quotient gives
\[
 1-\mu_N\le(\lambda_1+\eta+o(1))b^{-2}N^{-2/(d+2)}
\]
for any fixed \(\eta>0\). Explicitly the numerator is \((2d)^{-1}\sum_{x,i}|\varphi((x+e_i)/(bN^{1/(d+2)}))-\varphi(x/(bN^{1/(d+2)}))|^2\) and the denominator is the sum of the squared sampled values. Riemann sums give the continuum Dirichlet quotient in the displayed scale. Choose a vertex \(x_N\) where the squared unit Perron vector is at least \(1/|D_N|\). For even \(N\) the other eigenvalue contributions to the diagonal power are nonnegative, so \(K_N^N(x_N,x_N)\ge \mu_N^N/|D_N|\). By translation, the base walk from zero can confine to \(D_N-x_N\) and return with at least this probability. Its range then has at most \(|D_N|\) sites. Applying this event in (2), then sending \(\eta\downarrow0\) and optimizing \(b\), proves
\[
                  \log W_N(t)=-(\chi(t)+o(1))N^\alpha
                  \qquad(N\to\infty\text{ even}).                 \tag{3}
\]
In particular, the ratio of two half-return kernels to the full-return kernel has a determined exponential loss, not just incomparable positive constants.

## 3. Lower and upper bounds in the full Cayley metric

Write \(p_m(x,y)=\Pr_x(X_m=y)\). Symmetry, translation invariance and Cauchy–Schwarz in the semigroup identity give, for every \(x\) and all \(m\),
\[
  p_m(e,x)\le
   \big[u_{2\lfloor m/2\rfloor}\,u_{2\lceil m/2\rceil}\big]^{1/2}.
 \tag{4}
\]
Thus both parities at intermediate times are covered; when \(m\ge\delta N\), (3) bounds this by \(\exp(-\chi(a)m^\alpha+o(N^\alpha))\) uniformly. If \(\delta N\le j\le(1-\delta)N\), by the Markov property the bridge mass at \(x\) is \(p_j(e,x)p_{N-j}(x,e)/u_N\). The exponent loss in (3)–(4) is at least
\[
 \chi(a)\big(\delta^\alpha+(1-\delta)^\alpha-1\big)N^\alpha+o(N^\alpha).
\]
Its leading coefficient is strictly positive because \(0<\alpha<1\). The ball of integer radius \(R\) in the full Cayley metric has at most \(1+D+\cdots+D^R\) vertices for \(D=2dQ^2\). Sum the preceding point-mass bound over \(R=\lfloor cN^\alpha\rfloor\) and all the indicated integer times \(j\). Choose \(c>0\) small relative to the loss divided by \(\log D\); the number of times contributes only \(\log N=o(N^\alpha)\) to the exponent. This gives the lower half of (1). In particular it uses the full word metric, not the displacement of \(Y\).

For the upper half, the visited base set is connected and contains zero and every intermediate position. For any one time \(j\), a spanning-tree walk in that set, from zero to \(Y_j\), can visit all its vertices in at most \(2(V_N-1)\) steps: traverse off-path tree edges in both directions and the path to \(Y_j\) once. Choose one suitable arrival or departure switch at every vertex where the target lamp value is nonidentity, and use identity switches elsewhere. This realizes \(X_j\); hence \(\max_j |X_j|\le2V_N\). Here \(V_N\ge2\) for \(N\ge1\), so there are no isolated switching sites in the traversal. Directly from (2)–(3),
\[
 \Pr(V_N\ge KN^\alpha\mid X_N=e)
 \le \frac{e^{-aKN^\alpha}}{W_N(a)}
 \le e^{-(aK-\chi(a)+o(1))N^\alpha}.
\]
Taking \(K\) large proves (1).

In fact the pinned base range \(V_N/N^\alpha\) is exponentially concentrated about \(\chi'(a)=(1-\alpha)\chi(a)/a\). Indeed, under (2) its exponential moment at \(s\) is \(W_N(a-s)/W_N(a)\) for \(|s|<a\). By (3) the scaled logarithm tends to \(\chi(a)-\chi(a-s)\), whose derivative at zero is \(\chi'(a)\). Small positive and negative \(s\) in the exponential Markov bound give the two fixed-error tails. This last assertion concerns the projected range, not a sharp constant or limit law for the full Cayley displacement.
