# Local stationary and return-count tails for finite-cookie walks

Keep the model and notation from the [exact speed and analytic PGF proof](madden-et-al-excited-walk-exact-analytic-ballistic-speed.md). For every weakly elliptic i.i.d. word law with \(\delta>1\), there is an explicitly determined positive \(C(w)\), real analytic locally in the affine word-law coordinates, such that
\[
  \pi_n=C(w)n^{-\delta}+O(n^{-\delta-1}),\qquad
  \mathbb P(Z_\infty>n)\sim\frac{C(w)}{\delta-1}n^{1-\delta}.
\]
The number \(R\) of strict returns of the walk to its starting site satisfies
\[
  \mathbb P(R=n)=2^{\delta-1}C(w)n^{-\delta}+O(n^{-\delta-1}),\qquad
  \mathbb P(R>n)\sim\frac{2^{\delta-1}C(w)}{\delta-1}n^{1-\delta}.
\]
Here \(Z_\infty\) has law \(\pi\), equivalently the total left departures from the starting site. In particular at the zero-speed endpoint \(\delta=2\), the two tail constants are \(B_*\) and \(2B_*\) for the positive critical coefficient \(B_*\) in §4 of the speed note. The one-sided critical velocity coefficient is therefore \(1/(2B_*)\).

**Primary scope and priority.** [Basdevant–Singh, *On the speed of a cookie random walk*, publisher final Corollary 3.8, p. 641, equation (30)](https://link.springer.com/content/pdf/10.1007/s00440-007-0096-8.pdf#page=17) printed \(c(\log n)/n\) for the stationary tail at \(\alpha=\delta-1=1\). Their subsequent [*Rate of growth of a transient cookie random walk*, Proposition 2.3 and Remark 2.4, p. 816](https://www.cmap.polytechnique.fr/~arvind.singh/papers/cookieRates.pdf#page=6) explicitly rectified the earlier statement. Proposition 2.3 gives the integrated equivalent from their original first-order PGF asymptotic; **Remark 2.4 already states the sharp pointwise \(c/x\) tail** for nonnegative deterministic cookies at \(\alpha=1\), indicating the required second-order Taylor refinement and Tauberian theorem. The same paper already gives the pointwise equivalent for \(1<\delta<2\) in that model, and the first paper's Remark 3.9 pp. 641–642 already identifies the return-count PGF used below. Our contributions are the local probability expansions including the remainder for all \(\delta>1\), the explicit analytic leading constant, and the broader weakly elliptic i.i.d. word-law scope. The old deterministic critical tail and its correction are prior, not claims of discovery.

## 1. Singularity and noncancellation

Let \(a=\delta-1>0\). The functions \(Q,h_i\) constructed in (3) and (6) of the speed note are analytic for \(\Re t>0\) and for sufficiently large \(t\) in \(|\arg t|<3\pi/4\). The formulas agree on the overlaps. Hence in \(s=1-1/t\) they extend the stationary \(G(s)\) across the entire unit circle except \(s=1\) and into a sector there with \(|\arg(1-s)|<3\pi/4\). This gives a dented disk at 1 on taking a sufficiently small uniform outward thickening away from 1. For example, take any strictly smaller angle between \(\pi/2\) and \(3\pi/4\) for the sector condition in the dented disk. Computations below are in a fixed such disk.

If \(a\notin\mathbb N\), denote by \(q_{\rm raw}\) the coefficient of \(Q\) in \(F=\sum\pi_i h_i+q_{\rm raw}Q\) using the raw constant-jet particular solutions, before fixing their value at a base point. Equations (3), (4), (7) of the speed note give, for \(z=1-s\),
\[
 G(s)=P(z)+q_{\rm raw}z^{a}+O(|z|^{a+1}),
\tag{1}
\]
where \(P\) is a polynomial and we choose \(L>\delta\). If \(a=m\in\mathbb N\), let \(b_m\) be the outstanding coefficient of \(t^{-m-1}\) in the aggregate forcing after the jets through \(m-1\) have been matched, using the coefficients \(\pi_i\). It is computed by the finite rule (5) of the speed note. The resonant jet in \(t\) is \(-b_m t^{-m}\log t\). All later jets are affine in \(\log t\) because there is no later resonance. The homogeneous solution has an all-orders integer expansion in \(t^{-1}\) multiplying \(t^{-m}\): factor the monic numerator of \(A\) as \(\prod_j(t+\beta_j)\), counting repeated roots, and identify \(Q(t)=t\Gamma(t)^M/\prod_j\Gamma(t+\beta_j)\) by recurrence and asymptotic normalization. This equality holds first to the far right by iterating towards \(+\infty\), and then in the sector by analyticity. Sectorial Stirling expansion of the fixed gamma ratios then gives the claimed jets. Including the next log term in the particular solutions, we get
\[
  G(s)=P(z)+b_m z^m\log z+d_m z^{m+1}\log z
       +O(|z|^{m+2}(1+|\log|z||)).
\tag{2}
\]
The sign preceding \(b_m\) is plus because \(\log t=-\log z\).

The leading singularity cannot cancel. In fact [Kosygina–Mountford, *Limit laws of transient excited random walks on integers*, Lemma 8.1](https://arxiv.org/pdf/0908.4356#page=17), precisely for the weakly elliptic i.i.d. finite-cookie model, show that \(\mathbb P_0(\tau_n<\sigma_0)\sim c n^{-\delta}\), where \(\tau_n=\inf\{k:V_k\ge n\}\) and \(\sigma_0=\inf\{k\ge1:V_k=0\}\). The word model is a permitted environment by taking the word itself as the vector of quenched \(0/1\) strengths; their (A2) is exactly positivity of the probabilities of the two constant words. The stationary mass of \([n,\infty)\) is at least \(\mathbb P_0(\tau_n<\sigma_0)/\mathbb E_0\sigma_0\) by the regenerative occupation formula. If \(q_{\rm raw}=0\) in the noninteger case, (7) would give \(G(s)=P(1-s)+O(|1-s|^{L+1})\) for the chosen \(L>\delta\). If \(b_m=0\) in the integer case, all later log terms vanish by the linear triangular jet rule, and expansion of \(Q\) through \(L\) gives the same conclusion. In either case the coefficient bound below would give stationary tail \(O(n^{-L-1})\), contradicting the excursion lower bound.

## 2. Transfer, constants and analyticity

For any analytic remainder \(O(|1-s|^p(1+|\log |1-s||^B))\) in the dented disk with \(p>0\), its coefficient is \(O(n^{-p-1}(1+\log^B n))\). Indeed, deform Cauchy's circle to rays \(s=1+\rho e^{\pm i\theta}\) with \(\pi/4<\theta<\pi/2\) lying in the domain, a joining small circle \(|s-1|=1/n\) on the left side of the slit, and an outer arc of radius \(>1\) about 0. The near-circle part uses length \(O(1/n)\), \(|s|^{-n}=O(1)\). On the rays \(|s|\ge1+c\rho\); integrate \(\rho^p(1+|\log\rho|^B)e^{-cn\rho}\) for \(\rho\ge1/n\). The outer pieces are exponentially small. The exact coefficient of \(z^a\) is \(\Gamma(n-a)/(\Gamma(-a)\Gamma(n+1))\) for noninteger \(a\), and differentiating the identity at \(a=m\) gives coefficient \((-1)^{m+1}m!\Gamma(n-m)/\Gamma(n+1)\) of \(z^m\log z\) for \(n>m\). Thus (1)–(2) give the first claimed local equivalent with its error and the explicit value
\[
 C(w)=
 \begin{cases}
 q_{\rm raw}/\Gamma(1-\delta), &a\notin\mathbb N,\\
 (-1)^{m+1}m!\,b_m, &a=m\in\mathbb N .
 \end{cases}
\tag{3}
\]
The next log term in (2) is \(O(n^{-m-2})\); this is why there is no log loss in the displayed local error. Noncancellation and nonnegative coefficients prove \(C(w)>0\). At \(m=1\), \(b_1=B_*\) from (9) in the speed note. Summing the local expansion gives the tail equivalent.

To verify analyticity in (3), near \(\delta_0=m+1\) use the normalized particular solutions of §4 of the speed note and their holomorphic homogeneous coefficient \(\widehat q\). The raw coefficient equals
\[
 q_{\rm raw}=\widehat q-\sum_i\pi_i\,h_i(t_*)/Q(t_*).
\]
It has at most a simple pole. For each raw \(h_i\), multiplying by \(\delta-\delta_0\) and letting \(\delta\to\delta_0\) gives a homogeneous residue. Its large-\(t\) coefficient of \(t^{-m}\) is \(-b_{i,m}\) by (5), and the remainder is \(o(t^{-m})\) by (7). Thus the residue is \(-b_{i,m}Q\), and \(q_{\rm raw}\) has residue \(\sum_i\pi_i b_{i,m}=b_m\). Since \(1/\Gamma(1-\delta)=(-1)^{m+1}m!(\delta-\delta_0)+O((\delta-\delta_0)^2)\), their product removes the pole analytically and agrees with (3), including for vanishing nonconstant word probabilities. Off resonance analyticity follows directly from the finite solve.

## 3. Actual walk returns

Right transience allows the descending site counts before first hitting \(n\) to converge to the full counts. The total strict returns to 0 equal the full left departures from site 1 plus the full left departures from site 0: departures to \(-1\) necessarily come back, and arrivals from \(1\) are exactly its left departures. After taking \(n\to\infty\), the two counts have the stationary consecutive-pair law \((V_0,V_1)\), by the exact reverse spatial recursion and convergence of the initial-state law of \(V_{n-1}\) to \(\pi\). Thus the PGF of \(R\) is
\[
 H_R(s)=\sum_{i\ge0}\pi_i s^i g_i(s)
        =A(t)G(sf(s))+\sum_{i=0}^{M-2}\pi_i s^i r_i(t).
\]
The latter summands and \(A((1-s)^{-1})\) are analytic near \(s=1\); \(A(t)\to1\). The identity \(1-sf(s)=2(1-s)/(1+(1-s))\) preserves the sector after a slight reduction of aperture. Off \(s=1\), the map \(s\mapsto sf(s)\) takes the unit circle strictly into the unit disk, so the required continuation also holds there. Hence the leading noninteger power or resonant log coefficient in (1)–(2) is multiplied by \(2^a\); in the integer case the additive \(\log(2/(1+z))\) contributes only analytic terms. Transfer as in §2 proves the local result and the tail. This is a fixed-site full return count, not the favorite-site maximum or the lifetime/area of a backward excursion.
