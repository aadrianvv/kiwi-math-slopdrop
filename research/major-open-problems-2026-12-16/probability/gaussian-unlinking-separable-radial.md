# Gaussian polynomial unlinking for separable and orthogonal radial-block polynomials

Research draft, 18 December 2026.

**Theorem.** Let \(X\) be standard Gaussian in \(\mathbb R^n\), and let \(P,Q\) be real polynomials, with \(P\) nonconstant. Suppose that in an orthogonal decomposition \(E_0\oplus E_1\oplus\cdots\oplus E_\ell=\mathbb R^n\),
\[
 P(X)=P_0(X_0)+\sum_{j=1}^\ell P_j(X_j).
\]
Here \(P_0\) is an arbitrary polynomial of degree at most two on \(E_0\); each other \(P_j\) is either a one-variable polynomial of degree at least three on a one-dimensional block or a polynomial in \(\|X_j\|^2\) of degree at least two in its argument. There is no hypothesis on the degree, convexity, sign, or structure of \(Q\). If
\[
 \mathbb E[Q(X)^2\mid P(X)]=\mathbb E[Q(X)^2] \quad\text{a.s.},
 \tag{1}
\]
then \(P\) and \(Q\) depend on orthogonal subspaces. In particular this proves the U-conjecture whenever one polynomial is orthogonally separable, and in the more general radial-block class above. Any orthogonally separable summands of degree at most two can of course be absorbed in \(P_0\).

**Prior and scope.** The U-conjecture is due to Kagan–Linnik–Rao, *Characterization Problems in Mathematical Statistics* (1973), §§11.4–11.6, as cited and stated explicitly in [Hong–Hu, *Unlinking theorem for symmetric quasi-convex polynomials*, §1](https://arxiv.org/pdf/2012.14568#page=1). Their theorem concerns two even quasi-convex polynomials, and their introduction credits the planar case and earlier convex cases. See [Hargé's 2005 convex result](https://doi.org/10.1016/j.anihpb.2004.05.005) and [Malicet–Nourdin–Peccati–Poly, §1.5](https://arxiv.org/pdf/1503.02154#page=7) for a different class built from squares of fixed-chaos polynomials. Targeted searches for orthogonally separable, additive, or radial-block input did not locate this general one-sided result, even assuming independence rather than (1). We give a self-contained quadratic end step without a separate novelty claim for it; the 1973 monograph's individual special-case proofs were not directly accessible in this check. No unrestricted U-conjecture claim.

## 1. The upper tail of a sum is of the order of a dominant block tail

After replacing \(P\) by \(-P\) if necessary, at least one remaining degree-\(\ge3\) summand has an unbounded positive tail. Set \(Y_j=P_j(X_j)\); these are independent, including the quadratic residual \(Y_0=P_0(X_0)\). For each unbounded positive branch of a higher-degree summand, put \(r=|X_j|\) (choosing the appropriate sign of \(X_j\) in dimension one) or \(r=\|X_j\|\) in a radial block. The branch polynomial in \(r\) has some degree \(m\ge3\) and positive leading coefficient. It is increasing for sufficiently large \(r\); inverting it at height \(t\) gives
\[
 r=A t^{1/m}+B+C t^{-1/m}+O(t^{-2/m}),\qquad A>0.
\]
Indeed write \(r=t^{1/m}v\) in the polynomial equation and apply the analytic implicit-function theorem at \(t^{-1/m}=0\). The Gaussian radial tail in dimension \(h\) is a positive constant times \(r^{h-2}e^{-r^2/2}(1+o(1))\), by the elementary one-dimensional tail integral (in dimension one the single-sign Gaussian tail has the same form up to a constant). Thus each branch has tail
\[
 (c+o(1))\,t^{(h-2)/m}
  \exp\!\left[-a t^{2/m}-b t^{1/m}\right],\quad c,a>0.
 \tag{2}
\]
If a block has two contributing signs, add their tails. Among all positive branches choose a dominating one lexicographically: larger \(m\) first, then smaller \(a\), smaller \(b\), and finally larger power \((h-2)/m\). Ties have asymptotically positive finite ratios; all strict losers have ratio tending to zero. A block bounded above has no large positive tail, and the quadratic residual has some finite positive exponential moment, so is negligible compared with (2).

Let \(Y_i\) be the block containing a dominating branch, and \(F(t)=e^{-H(t)}\) for large \(t\), with
\[
 H(t)=a t^\alpha+b t^{\alpha/2}-\kappa\log t,\qquad 
 \alpha=2/m\in(0,1),\qquad \kappa=(h-2)/m .
\]
Then \(\Pr(Y_i>t)\asymp F(t)\), \(\Pr(Y_j^+>t)\le O(F(t))\) for all \(j\), and \(F(t+C_0)\sim F(t)\) for every fixed \(C_0\).

We record an elementary upper convolution bound to justify that no separate one-big-jump result is needed. For large \(t\), \(H\) is increasing and concave, \(H'(t)\sim a\alpha t^{\alpha-1}\), and \(H(t)-tH'(t)\sim a(1-\alpha)t^\alpha\). A nonnegative variable with tail bounded by \(O(F(t))\) can be stochastically dominated by a variable with survival function \(1\) to a sufficiently large starting point \(t_0\) and \(e^{H(t_0)-H(t)}\) thereafter. Two independent such dominators may use the same \(t_0\). Their sum exceeds \(t\) with probability \(O(F(t))\): choose \(L=t^\epsilon\) with \(0<\epsilon<1-\alpha\). A summand exceeding \(t-L\) costs \(O(F(t-L))=O(F(t))\). If both exceed \(t/2\), the cost divided by \(F(t)\) tends to zero since \(2H(t/2)-H(t)\sim a(2^{1-\alpha}-1)t^\alpha>0\). Otherwise the smaller summand is in \([L,t/2]\). Integrating against its density and dividing by \(F(t)\), this probability is at most a constant times
\[
 \int_L^{t/2} H'(y)\exp\bigl[-H(y)+H(t)-H(t-y)\bigr]\,dy .
\]
Since \(t-y\ge y\), concavity gives \(H(t)-H(t-y)\le yH'(t-y)\le yH'(y)\). The resulting integrable tail bound tends to zero. This proves the pair bound, and iteration covers a fixed finite number of independent summands using fresh dominators at each step. Applying it to \(Y_j^+\) proves
\[
 \Pr(P>t)\le O(F(t)).
 \tag{3}
\]

## 2. Dominant-tail removal of a block

Assume \(Q\) depends on the dominant block \(E_i\), and let \(s\ge1\) be its largest degree in that block. Its leading part in the block is a nonzero homogeneous polynomial in \(X_i\), with polynomial coefficients in the other variables. On the selected sign of a one-dimensional block, this leading coefficient is nonzero on some compact box of positive Gaussian measure in the other variables; on a radial block choose, in addition, a compact spherical patch of positive surface measure on which the leading homogeneous part is bounded away from zero. Such a product box and patch exist by continuity and nonvanishing at some pair of arguments, and the sign restriction in one dimension only contributes a fixed factor \((\pm1)^s\). All lower block-degree coefficients are bounded there. Therefore throughout this region, for large radius in the selected branch,
\[
 |Q(X)|\ge c\,r^s .
\]

The other summands of \(P\) are bounded below on the chosen box. For a sufficiently large fixed \(C_0\), taking the selected branch of \(Y_i>t+C_0\) and the chosen box therefore implies \(P>t\). Gaussian direction in a radial block is independent of its radius, and the other blocks are independent of both. Thus the event just described has probability \(\asymp F(t)\) by (2); on it \(r\ge c' t^{1/m}\). Together with (3) this implies that \(\mathbb E[Q^2\mid P>t]\) grows at least as a positive constant times \(t^{2s/m}\). This contradicts (1). Hence \(Q\) omits \(E_i\) identically.

It remains to retain (1) after deleting this summand of \(P\). We give the needed deconvolution point explicitly. If \(Y_i=p(Z)\), \(Z\) a standard normal, then \(\phi_i(t)=\mathbb E e^{itY_i}\) is real analytic on each of \((-\infty,0)\) and \((0,\infty)\). For \(Y_i=p(\|X_i\|^2)\) the same is true. To see this, write the integral on a half-line, splitting the ordinary normal integral into its two signs. In the radial case its weight is a constant times \(r^{h-1}e^{-r^2/2}\); in the single-sign normal case it is a constant times \(e^{-r^2/2}\). At fixed nonzero real \(t_1\), rotate each complex integration ray by a small constant angle \(\eta\) of the sign making the real part of the leading term of \(it_1 p(\pm r)\) (or \(it_1 p(r^2)\)) strictly negative. Choose \(|\eta|<\pi/(4m)\) for the degree \(m\) in \(r\). On the intervening large circular arcs, with positive or negative angle \(\gamma\) from zero to \(\eta\), that leading real part is at most \(-c r^m|\gamma|\), lower-degree terms have real part \(O(r^{m-1}|\gamma|)\) for real \(t\) of fixed sign near \(t_1\), and the Gaussian always contributes at most \(-c' r^2\). Hence the arcs vanish. On the fixed rotated ray the leading term is uniformly decaying for complex \(t\) near \(t_1\), and dominated holomorphic integration applies. The rotated integral agrees on the real interval, proving the assertion. Continuity at zero and \(\phi_i(0)=1\) now imply that its real nonzero set is dense.

Write \(R=P-Y_i\). Since \(Q\) omits its \(i\)-th block, \(Y_i\) is independent of \((R,Q)\). Equation (1) gives for all real \(t\)
\[
 0=\mathbb E[(Q^2-\mathbb E Q^2)e^{itP}]
  =\phi_i(t)\,\mathbb E[(Q^2-\mathbb E Q^2)e^{itR}].
\]
By dense nonvanishing and continuity the second factor vanishes identically. Uniqueness of Fourier transforms for finite signed measures gives \(\mathbb E[Q^2\mid R]=\mathbb E Q^2\). We may repeat, changing the sign of the residual if needed to find a positive tail of degree at least three. After finitely many removals, \(Q\) omits all the higher-degree blocks, and (1) holds for the quadratic residual.

## 3. Quadratic and linear residuals

Orthogonally diagonalize the real symmetric quadratic part of \(P_0\). If nonzero, choose its sign so the maximal eigenvalue \(\lambda>0\), and let \(E\) be that entire eigenspace. Tilt the Gaussian by \(e^{tP_0}\) for \(0<t<1/(2\lambda)\). Under the tilted probability measure the coordinates are independent normals, with variances \((1-2t\lambda_j)^{-1}\) and means \(t b_j/(1-2t\lambda_j)\) in an eigenbasis with linear coefficients \(b_j\). By (1), \(\mathbb E_t[Q^2]=\mathbb E[Q^2]\) throughout the interval. All the variances on \(E\) diverge to the same \(v\) at the upper endpoint, while the other means and variances converge to finite values with strictly positive limiting variances.

If \(Q\) has degree \(s\ge1\) in \(E\), expand it after substituting \(X_E=\mu_E+\sqrt v\,Z_E\), with \(Z_E\) standard Gaussian. The degree-\(s\) Hermite-chaos coefficients in \(Z_E\) are exactly \(v^{s/2}\) times the original leading-in-\(E\) monomial coefficients, in the monic Hermite basis. Neither the shift nor lower terms affect them. Orthogonality therefore gives \(\mathbb E_t[Q^2]\ge c v^s\) near the endpoint, since at least one coefficient is a nonzero polynomial in the remaining variables and their limiting normal law has full support. This contradicts the constancy. Thus \(Q\) omits \(E\).

The removed independent summand here is quadratic plus linear. Its characteristic function has no real zero: each coordinate factor for \(\alpha Z^2+bZ\) is \((1-2it\alpha)^{-1/2}\exp[-t^2b^2/(2(1-2it\alpha))]\). The same deconvolution retains (1); repeat until the remaining input is linear or constant. For a nonzero linear input, tilt by an arbitrary \(e^{t b\cdot X}\) and rotate its direction to one axis. That coordinate is shifted by \(t\|b\|\). If \(Q\) has positive degree \(s\) in it, its tilted second moment is a polynomial in \(t\) with positive leading coefficient at \(t^{2s}\), another contradiction. Thus \(Q\) also omits that line. All removed spaces are orthogonal, \(P\) depends only on them, and \(Q\) depends only on their orthogonal complement.