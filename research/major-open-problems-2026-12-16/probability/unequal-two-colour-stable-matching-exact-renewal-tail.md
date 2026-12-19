# Exact partner distances for unequal two-colour stable matching on a renewal line

Research proof, 19 December 2026.

Take the Palm version of an iid renewal line with positive atomless gap distribution \(F\), and independently colour its points red with probability \(p\) and blue with probability \(r=1-p\), both positive. Only opposite colours may match; preference is by distance. Let \(X\) be the distance to the stable partner, including infinity. Define
\[
 a=2\sqrt{pr},\quad
 G(t)=\frac12\sum_{\substack{m\ge1\\m\ {\rm odd}}}\frac{a^m}{m}F^{*m}([0,t]).
\]
Then \(\Pr(X>t)=\cosh(2G(t))-a\sinh(2G(t))\). In a finite interval of \(m\) gaps with prescribed unlike end colours, conditional on total length the probability its endpoints match at their full-interval time is \(a^{m-1}/m\) for odd \(m\) and zero for even \(m\). If \(p>r\), put \(b=p-r\), \(G_\infty=\frac12\operatorname{artanh}a\) and \(\delta(t)=G_\infty-G(t)\). The colour-Palm tails are \(b\cosh^2\delta(t)/p\) for red, and \(b\sinh^2\delta(t)/r\) for blue. In the Poisson model of total intensity \(\lambda\), writing \(\beta=\lambda(1-a)>0\), this gives the unconditional finite-distance tail
\[
             \Pr(t<X<\infty)\sim \frac{b}{8\beta^2}\,t^{-2} e^{-2\beta t}.
\]
Interchange colours when \(p<r\). At \(p=r\) the formula is the two-colour specialization of the [equal-colour renewal law](holroyd-martin-peres-equal-colour-stable-matching-exact-renewal-tail.md).

## Interval transforms

We use the clipping and survival-cut proof of the linked equal-colour manuscript, §§1–2. Those arguments do not require equal probabilities: two ends of an admissible crossing edge have different colours, and any interior point has a compatible endpoint. A long monochromatic run still has positive probability; together with the descending-chain argument for atomless gaps, this gives the same well-defined cutoff matchings and positive one-sided survivals at all finite times.

Write \(\pi_1=p,\pi_2=r\). Define the interval matrix measures with the same event that both endpoints survive and all interior points are matched, but with weight \(\sqrt{\pi_i\pi_j}\) for prescribed ends \(i,j\), instead of the right-end weight \(\pi_j\). This is conjugation by \(\operatorname{diag}(\sqrt{\pi_i})\) of the right-end kernel. Each interior gluing point then acquires its full colour weight in the product of adjacent segments. The full-length compatible-end event measures give \(C_v(dt)=c_v(dt)\sigma\), where \(\sigma\) swaps the two coordinates; the equality of entries follows from reflection of the finite gap interval. Here \(v\) marks the number of gaps as before. Let \(K_t(z,v)\) be the Laplace transform of the weighted interval kernel, where \(z>0\). The identical gain and loss decomposition gives
\[
  dK=(K\sigma K-\sigma)e^{-zt}c_v(dt),\qquad
  K_0=xww^{\mathsf T},\quad x=v\widehat F(z),\quad w=(\sqrt p,\sqrt r)^{\mathsf T}.
\]
At zero discount \(K_t(0,1)\) has the strictly positive eigenvector \((\sqrt{\pi_i}s_i(t))_i\) with eigenvalue one, by splitting at the first surviving point to the right of a surviving root; \(s_i(t)\) denotes half-line survival given colour \(i\). Thus its Perron root and operator norm are one. For \(0<v\le1\) and \(z>0\), the symmetric nonnegative matrix \(K_t(z,v)\) is entrywise bounded by \(K_t(0,1)\), and its \(i\)-th diagonal entry falls by at least \(\pi_i(1-v\widehat F(z))\): the next-neighbour same-colour contribution persists forever and already has this discount. Testing a nonnegative Perron vector therefore gives the uniform bound \(\|K_t(z,v)\|\le1-\min_i \pi_i(1-v\widehat F(z))<1\). Compatible offdiagonal entries tend to zero; they are bounded by \(e^{-zt}K_{t,12}(0,1)\le e^{-zt}\) since their length is at least \(t\).

Use the Cayley transform \(U=(I+K)(I-K)^{-1}\). The product rule for continuous Stieltjes functions and \(2(I-K)^{-1}=U+I\) give
\[
  dU=-(U\sigma+\sigma U)e^{-zt}c_v(dt),\qquad
  U_t=e^{-H_t\sigma}\left(I+\frac{2x}{1-x}ww^{\mathsf T}\right)e^{-H_t\sigma},\quad
  H_t=\int_{(0,t]}e^{-zh}c_v(dh).
\]
The strictly positive eigenvalues of \(U_t\) stay bounded above and away from zero by the uniform norm bound on \(K_t\), so \(H_\infty<\infty\); equivalently this follows by testing \(U_t\) on an eigenvector of \(\sigma\) with eigenvalue \(-1\). Its offdiagonal entry tends to zero by the uniform bound and the vanishing offdiagonal of \(K\). For any symmetric matrix with diagonal \(u,v\) and offdiagonal \(d\), conjugating by \(e^{-H\sigma}\) makes its offdiagonal \(d\cosh(2H)-(u+v)\sinh(2H)/2\). For \(U_0\) this gives
\[
 H_\infty=\tfrac12\operatorname{artanh}(a v\widehat F(z)).
\]
Expanding in \(v\) and using uniqueness in each Laplace coefficient gives the odd-\(m\) part of \(c_v\) as \(\tfrac12 a^m F^{*m}/m\), with all even coefficients zero. Dividing by the prescribed-end weight \(\sqrt{pr}=a/2\) gives the finite-bridge formula.

## Survival and Poisson asymptotics

Let \(s_i(t)\) be survival of a type \(i\) root on the right half-line. The compatible matching hazard, cutting at its potential partner, is \(-ds_i=\sum_j s_j(\pi_j/\sqrt{\pi_i\pi_j})C_{1,ij}\). Accordingly \(w_t=(\sqrt p\,s_1(t),\sqrt r\,s_2(t))^{\mathsf T}\) satisfies \(dw_t=-\sigma w_t\,dG\) and \(w_t=e^{-G\sigma}w\). The left and right sides are independent conditional on the root colour, hence the unconditional tail is \(\|w_t\|^2=\cosh(2G)-a\sinh(2G)\). For \(p>r\), \(e^{-G_\infty\sigma}w=(\sqrt b,0)^{\mathsf T}\), so \(w_t=(\sqrt b\cosh\delta,\sqrt b\sinh\delta)^{\mathsf T}\). This also recovers the classical difference-of-densities unmatched fraction.

For exponential gaps, convolution gives \(G'(t)=e^{-\lambda t}\sinh(a\lambda t)/(2t)\). Thus \(\delta(t)\sim e^{-\beta t}/(4\beta t)\), while \(\Pr(t<X<\infty)=b(\cosh(2\delta)-1)\sim2b\delta^2\), as claimed.

**Scope and priority.** The two-colour Poisson stable matching and equal-intensity order bounds are classical in [Holroyd–Pemantle–Peres–Schramm](https://arxiv.org/abs/0712.1867); the discussion in [Amir–Angel–Holroyd, arXiv §8](https://arxiv.org/pdf/1605.06485#page=38) concerns stable distances and multi-colour compatibility. The present claim is the exact unequal-intensity law, leading constants, and atomless-renewal bridge formula, not the known unmatched intensity or a result for unequal probabilities in three or more colours. Targeted searches did not locate the exact law. It is part of the one-dimensional stable matching package, not a separate placement.
