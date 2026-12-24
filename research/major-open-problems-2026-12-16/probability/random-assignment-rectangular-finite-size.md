# The first distributional correction for strictly rectangular random assignment

Research draft, 18 December 2026. The proof was independently checked; exact priority remains open to further literature review. This extends the separate square proof, for which the limiting uniqueness input is Aldous's 2001 theorem.

For \(n\le m\), let \(C_{n,m}(g)\) be the minimum total cost to match all \(n\) left vertices to distinct right vertices in \(K_{n,m}\), with independent edge values \(g(X_e)\), \(X_e\sim{\rm Exp}(1)\). Suppose \(g\) is nonnegative and nondecreasing, \(\mathbb E g(X_e)^2<\infty\), and \(g(x)=a x+b x^2+o(x^2)\) as \(x\downarrow0\), \(a>0\). Let \(\rho_m=n/m\to\rho\in(0,1)\). Then
\[
\begin{split}
\mathbb E C_{n,m}(g)
 &=a\operatorname{Li}_2(\rho_m)+\frac{1}{m}\left\{
 -\frac a2\left[1+\frac{1-\rho_m}{\rho_m}\log(1-\rho_m)\right]
 +b\,J(\rho_m)\right\}+o(m^{-1}),\\
J(u)&=2\operatorname{Li}_3(u)+\int_0^u\frac{\log^2(1-y)}{y}\,dy .
\end{split}
\tag{1}
\]
Here \(\operatorname{Li}_j\) is the usual polylogarithm; all arguments in (1) belong to \((0,1)\). The genuinely new input is the strictly rectangular local optimal law and its asymptotic essential uniqueness. The exponential finite-size term in (1) is just an expansion of the known exact exponential mean.

The normalizations are important: set \(\xi_e=mX_e\) and root on a uniformly sampled left vertex, unless stated otherwise. The optimal selected \(\xi_e\) converges to \(W_\rho\) with
\[
 \mathbb E W_\rho =\operatorname{Li}_2(\rho)/\rho,\qquad
 \mathbb E W_\rho^2=J(\rho)/\rho .
 \tag{2}
\]
Any sequence of assignments whose expected total exponential cost differs from the minimum by \(o(1)\) disagrees with the exponential optimum on \(o(n)\) left vertices in expectation.

## 1. Endogenous messages on the two-type Poisson tree

The local limit consists of types \(L,R\), alternating on edges of the tree. The outgoing edges to children carry Poisson point processes of lengths on \((0,\infty)\) of rates 1 at \(L\) and \(\rho\) at \(R\), independently at each vertex. For an all-vertex root take type probabilities \(\pi_L=\rho/(1+\rho)\), \(\pi_R=1/(1+\rho)\). The law is involution invariant: the intensity of Palm left-to-right root edges is \(\pi_L\,d\xi\), that of right-to-left root edges is \(\pi_R\rho\,d\xi\); deleting such a Palm edge gives the independent root components of its two types. Rerooting a marked local limit below will preserve the same identity. Perfect matching is required at \(L\) and optional at \(R\).

For the component on the first node's side of an oriented edge, write \(X\) for the left cavity message, \(Z\) for the right cavity message. Precisely the recursive equations on each such component are
\[
 X=\min_i(\xi_i+Z_i),\qquad
 Z=\max(0,\sup_i(X_i-\xi_i)).
 \tag{3}
\]
They admit finite nonnegative endogenous solutions with left survival and right CDF
\[
 S(x)=\frac{1}{\rho+(1-\rho)e^x},\qquad G(z)=1-\rho S(z),
 \qquad x,z\ge0.
 \tag{4}
\]
In particular \(G(0)=1-\rho>0\). To prove this without a separate endogeny assumption, start both messages at zero and iterate monotonically up each rooted subtree. The marginal recursion preserves the pair (4), as seen from Poisson thinning:
\[
 S(x)=\exp\Big(-\int_0^xG(s)\,ds\Big),\qquad
 G(z)=\exp\Big(-\rho\int_z^\infty S(s)\,ds\Big).
\]
Thus the iterates are stochastically bounded by (4), inductively using the monotonicity in (3) and independent child subtrees. Their limits are finite, also in \(L^1\), almost surely on a countable tree. The supremum commutes with monotone limits; for the minimum, the limiting value is finite and only finitely many raw edge lengths below any fixed bound can compete. Child limits remain independent. The limiting \(S,G\) therefore solve the two displayed integral equations. Both differentiate on \(x>0\), with \(S'=-GS,\ G'=\rho SG\), \(S(0)=1\), \(S(\infty)=0,\ G(\infty)=1\). Thus \(G+\rho S=1\) and the unique solution is (4).

This gives all messages toward the root. The messages away from a chosen root are then obtained by induction along the finite path from the root: at the next vertex one adds only the single parent contribution to a finite extremum over child messages. Equivalently all the messages are limits of the same zero iteration on every oriented edge of its root-free tree. This latter characterization makes the assignment endogenous (measurable from the edge lengths and types) and equivariant under rerooting.

Let \(M_*\) be the canonical matching: at \(L\) choose the unique lowest cost \(\xi+Z_{R\to L}\); at \(R\) take the unique highest score \(X_{L\to R}-\xi\) if positive, otherwise leave unmatched. The edge conditions agree precisely when
\(\xi<X_{L\to R}-Z_{R\to L}\). Poisson marking gives no ties or zero score at the root (the raw edge weights have continuous density and cavity marks are independent on child subtrees); the same a.s. assertions at all vertices follow by involution invariance along edges with bounded weight, then by iteration and a countable union. The full right-root maximum including 0 has law \(G\); thus exactly probability \(\rho\) of the right roots are matched.

## 2. Optimality and strictness via a fresh zero mark

The following is a strictly rectangular counterpart to the spatially invariant matching argument in [Aldous, *The \(\zeta(2)\) limit in the random assignment problem*, 2001, §3.5](https://arxiv.org/pdf/math/0010063#page=21). All root expectations \(E_L,E_R\) are conditional on the indicated root type.

At a left vertex let \(A_1<A_2\) be the two lowest adjusted costs \(c=\xi+Z_{R\to L}\), and \(d_L=A_2-A_1\). At a right vertex let \(B_1\ge B_2\) be the two highest scores \(X_{L\to R}-\xi\) when supplemented by two zeros. Put \(d_R=B_1-B_2\), equal to 0 if canonically unmatched. On a canonical edge \(uv\), \(A_1=\xi+Z_{v\to u}\), \(A_2=X_{u\to v}\), \(B_1=X_{u\to v}-\xi\), \(B_2=Z_{v\to u}\), so \(d_L=d_R\) there. Both gaps are integrable (the two lowest adjusted costs at the left root are bounded stochastically by the second rate-\((1-\rho)\) arrival, and \(B_1\) has law (4) at the right root).

Let \(M\) be any jointly involution-invariant matching with every left vertex matched, and finite mean weight per left root. Define \(D_L\) as the adjusted cost of its chosen left edge minus \(A_1\). At a matched right root define \(D_R=B_1-(X_{L\to R}-\xi)\) for its chosen edge, and at an unmatched right root put \(D_R=B_1\). All terms are integrable: the left/right Palm transport on the chosen edge transfers the opposite message at cost at most these integrable order statistics plus the finite mean selected weight. Denote by \(I_L,I_R\) the indicators of disagreement from \(M_*\), with unmatched compared as a separate choice. On a noncanonical edge at \(R\) the excluded-parent \(Z\) equals \(B_1\); on a canonical edge \(Z=B_1-d_R\). Thus, writing \(c(M)=E_L \xi_M\),
\[
 c(M)-c(M_*)=E_L[D_L-d_L I_L]
                   +\rho^{-1}E_R[B_1\,\mathbf1_{\{R\text{ unmatched in }M\}}]\ge0.
 \tag{5}
\]
To see the algebra, express \(c(M)=E_L(A_1+D_L)-\rho^{-1}E_R[Z_{R\to M(R)}\mathbf1_{\{R\text{ matched in }M\}}]\) by chosen-edge transport. Compare to the same expression for \(M_*\); transport of the gap on **canonical** edges identifies \(E_L[d_LI_L]=\rho^{-1}E_R[d_R I_R]\), since canonical partners agree about whether that very edge is removed in \(M\), and \(d_R=0\) for canonically unmatched. The errors in (5) are nonnegative as \(D_L\ge d_L\) at any changed \(L\).

The other direction gives
\[
 c(M)-c(M_*)=\rho^{-1}E_R[D_R-d_R I_R]\ge0.
 \tag{6}
\]
Indeed the right-root matched edge length is \(X_{L\to R}-B_1+D_R\); the last two terms sum to zero when unmatched. On the left, \(X_{L\to R}\) equals \(A_2\) for a canonical chosen edge and \(A_1\) otherwise. Transport and the same paired gap give (6).

Suppose equality. By (5) every altered left partner must be its second cheapest, and no canonically matched right vertex can become unmatched. Both matchings have the same right-side matched probability \(\rho\) by transport, so no canonically unmatched right vertex can become matched either. By (6) each changed canonically matched right vertex must choose its (necessarily positive) second score. Thus a difference at a left root would force an infinite alternating path. Start by the root's second edge, then its right endpoint's canonical edge, then the new left endpoint's second edge, and so on. This is an injective downward path on the rooted tree, because the edge used to arrive is alternately noncanonical at the right endpoint and canonical at the left endpoint.

In fact the deterministic candidate path which follows these rules dies almost surely, without any conditioning on \(M\). At the left root look at the second lowest point of the marked Poisson process of adjusted costs \(s=\xi+Z\). For a fixed adjusted cost \(s\), the mark has conditional law \(dG(z)\mathbf1_{z\le s}/G(s)\): the unadjusted rate is \(d\xi\,dG(z)\), so use the change of variables \(\xi=s-z\). The probability of a zero mark is at least \(1-\rho\). If \(Z=0\), this right endpoint is canonically unmatched (the noncanonical edge from the parent has negative score, since its adjusted cost is strictly above the first), and the path stops. Otherwise the right endpoint chooses its canonical child by maximizing \(X_i-\xi_i\) in that subtree. To choose this child one only needs each child's \(X_i\) and the incident edge lengths, not the interior of the child's selected-minimum branch. The reached left child has its parent edge canonical, so its second edge is precisely the minimum among its own children, whose adjusted value was the exposed \(X_i\). Conditional on this value the same mark law applies, now for the first adjusted arrival, with probability at least \(1-\rho\) of killing the path. Formally reveal only the adjusted values when choosing the first/second left child and its attached \(Z\) when it is selected; at the next right vertex reveal the child \(X\)'s and incident raw lengths to choose its canonical child. Independent subtrees and the marking formula give the stated conditional bound at every new left stage; the past reveal depends on the new chosen left subtree only through its \(X\). The probability of surviving \(j\) stages is at most \(\rho^j\). Thus \(M=M_*\) at the root almost surely in the equality case.

## 3. Selected length and its moments

By Mecke's formula the selected length at the left root has density \(h_\rho(t)=\mathbb E S(t+Z)\) on \(t>0\): for a proposed marked edge the event that no other edge beats adjusted cost \(t+Z\) has precisely that probability. From (4), \(U=S(Z)\) has law \((1-\rho)\delta_1+\rho\,{\rm Uniform}(0,1)\), and
\[
 \Pr(W_\rho>t)=\frac1\rho\mathbb E\log\left(1+\frac{\rho U}{1-\rho U} e^{-t}\right).
\]
Indeed integrate \(S(s+Z)\) in \(s\ge t\), using \(d\log(1-\rho S(x))/dx=\rho S(x)\). For integers \(j=1,2\), nonnegative tail integration and the real integral of the polylogarithm at negative arguments give
\[
 \mathbb E W_\rho^j
 =-\frac{j!}{\rho}\mathbb E\operatorname{Li}_{j+1}(-\rho U/(1-\rho U))
 =-\frac{j!}{\rho}\int_0^\rho
              \operatorname{Li}_j(-y/(1-y))\,\frac{dy}{y}.
\]
For the last equality integrate by parts with \(d(y-1)=dy\) to cancel the explicit atom term. For \(j=1\) use \(\operatorname{Li}_1(-y/(1-y))=\log(1-y)\), for \(j=2\) use the usual dilogarithm identity \(-\operatorname{Li}_2(-y/(1-y))=\operatorname{Li}_2(y)+\frac12\log^2(1-y)\) on \(0<y<1\) (alternatively differentiate it and compare at 0). This proves (2).

## 4. Finite optimal assignments and the \(1/m\) comparison

The exact exponential mean for matching the entire smaller side is the Coppersmith–Sorkin sum, proved independently by [Linusson–Wästlund](https://doi.org/10.1007/s00440-003-0306-3) and [Nair–Prabhakar–Sharma](https://web.stanford.edu/~balaji/papers/parisi.pdf):
\[
 \mathbb E C_{n,m}(X)=\sum_{\substack{i,j\ge0\\i+j<n}}
       \frac1{(n-i)(m-j)}
    =\sum_{r=1}^n\frac1r\sum_{j=0}^{r-1}\frac1{m-j}.
 \tag{7}
\]
In particular it tends to \(\operatorname{Li}_2(\rho)\). A short objective-method argument upgrades this cost convergence to marked convergence. At any fixed bound \(A\) on edge lengths \(\xi\), any fixed depth neighborhood around a uniform vertex converges to the alternating Poisson tree truncated at \(A\): exploration with a fixed number of discovered vertices asymptotically sees independent Poisson offspring (the rare-edge probability is \(A/m+O(m^{-2})\), the two available side sizes are \(m,n\), and collisions in a fixed-size exploration are \(O(1/m)\)). The cutoff-edge marks tend to uniform lengths on \([0,A]\). Truncating exploration size first is valid by its bounded mean at each fixed depth, uniformly for \(n/m\) in a compact subset of \((0,1)\). The neighborhoods with finitely many assignments marked are tight by the same argument, as the new decorations are finite-valued edge and vertex flags. A diagonal subsequential limit at all integer cutoffs and depths exists and is consistent; fixed thresholds are continuity points of edge lengths. Involution invariance passes by the finite-edge mass transport of the finite uniform-root graph; at each cutoff its root degree has bounded second moment so the transport against bounded cylinder tests converges, and monotone limits extend it to the full marked tree. Finite uniformly bounded expected total exponential costs imply bounded mean selected \(\xi\) at a uniform left root (scale factor \(m/n\)); the probability that its marked edge escapes above a cutoff \(A\) is \(O(1/A)\). Thus every left root is matched in the limit and each right vertex has at most one edge; these local properties extend to all vertices by rerooting. Fatou with truncated selected cost bounds the mean left-selected cost of each limit by the liminf of the corresponding means along its chosen subsequence.

Hence any exponential near-optimum in expectation has a limit with cost at most \(\operatorname{Li}_2(\rho)/\rho\) per left root. By (2), (5) and strictness, every such limit is canonical. Apply the same reasoning to the joint marking of two near-optimal assignments. Both markings then agree at the root (by endogeny: \(M_*\) is determined by the very same underlying lengths), and by first ignoring lengths above a large cutoff, this proves vanishing expected disagreement fraction in the finite problem. The same argument proves convergence of the selected length to (2).

For completeness, the simultaneous order-statistic repair from the square result works over a compact aspect-ratio interval in \((0,1)\) as follows. Set \(\ell_j=1+\log(m/j)\), and make an edge cheap at level \(j\) if \(X_e\le A\ell_j/m\). Put \(q=\lfloor n/4\rfloor\). For \(j\le u\le q\), failure that some size-\(u\) set on either side has fewer than \(2u\) cheap neighbors is bounded by
\[
 2\binom mu\binom m{2u}\exp[-(A\ell_j/m)u(n-2u)]
 \le2\exp[-(cA-3)u\log(em/u)]
\]
with \(c>0\) uniform on the ratio interval. All opposite \(q\)-sets have an edge at threshold \(A/m\) except with probability at most \(4^m e^{-Aq^2/m}\). Consequently, with \(A\) chosen sufficiently large, both conditions hold at all levels with probability \(1-O(m^{-D})\) for any fixed desired \(D\). These conditions concern the whole graph, so also hold for any adaptively chosen partial matching. At deficiency \(j\) start forward alternating reachability from the \(j\) unmatched left vertices, and backward reachability from the at least \(j\) unmatched right vertices, using level-\(j\) cheap edges forward and matched edges backward. Either augment immediately, or the reached sets double until each side reaches \(q\), at which point a cheap edge joins them. Removing cycles gives an augmenting path using \(O(\ell_j)\) new cheap edges. A forward traversal of a matched edge cannot survive on this simple path, since it would be followed by the reverse edge. Removing the largest \(s\) edges in an optimal matching for either nonnegative model \(X\) or \(g(X)\), then augmenting for \(j=s,\ldots,1\), bounds their total cost by \(O(m^{-1}\sum_{j\le s}\ell_j^2)=O(s\ell_s^2/m)\). The \(s\)-th largest selected underlying \(X\) in either optimum is therefore \(O(\ell_s^2/m)\): for \(g\) use monotonicity and \(g(x)\ge ax/2\) sufficiently near 0. All constants can be held uniform on the ratio interval.

Write \(M_X,M_g\) for the two coupled optima, and \(T_r(M)=n^{-1}\sum_{e\in M}(mX_e)^r\). The last bound gives bounded \(T_r\) for each fixed \(r\) on the simultaneous event, since \(n/m\) is bounded below and \(\int_0^1(1-\log x)^{2r}\,dx<\infty\). On the bad event \(T_r\le (m^r/n)\sum_e X_e^r\), whose \(L^2\)-norm is \(O(m^{r+1})\); choose \(D=40\), for example for \(r\le4\). The Taylor bound on the good event gives \(g(M)-aX(M)=O(1/m)\) for either optimum (absolute value), implying \(0\le X(M_g)-X(M_X)\le O(1/m)\). On its complement bound \(X(M_g)\) by the total sum of exponential costs, whose \(L^2\) norm is \(O(m^2)\). Hence the near-optimality statement just proved applies to \(M_g\). With \(K/n\) their disagreement fraction, rowwise cancellation and Cauchy–Schwarz give
\[
 |T_2(M_g)-T_2(M_X)|\le (K/n)^{1/2}\big(T_4(M_g)^{1/2}+T_4(M_X)^{1/2}\big),
\]
which tends to 0 in expectation. The root convergence and bounded fourth moment now give \(\mathbb E T_2(M)\to\mathbb E W_\rho^2\) for both.

The same elementary optimality sandwich as for the square model bounds \(C_{n,m}(g)-aC_{n,m}(X)\) between \(g(M_g)-aX(M_g)\) and \(g(M_X)-aX(M_X)\). On the good event each of these is \(b\,n m^{-2} T_2(M)+o(m^{-1})\) uniformly, since the largest underlying \(X\) tends to zero. On its complement, the middle difference multiplied by \(m\) contributes \(o(1)\) in expectation by the \(L^2\) bound \(O(m^3)\) on \(m\sum_e(g(X_e)+aX_e)\). This proves the coefficient \(b J(\rho_m)\) in (1). The exponential part follows by applying the trapezoidal rule to the inner sum in (7), uniformly for \(r\le n\):
\[
 \sum_{j=0}^{r-1}\frac{1}{m-j} =
 -\log(1-r/m)+\frac{1-(1-r/m)^{-1}}{2m}+O(r/m^3).
\]
Then apply it once more to the smooth function \(-\log(1-u)/u\) (value 1 at \(u=0\)); the other term, summed after dividing by \(r\), is \(\frac1{2m}\log(1-\rho_m)+O(m^{-2})\). This yields exactly the stated exponential term.

**Prior and scope.** The objective method, cost-gap strategy and balanced full matching are from Aldous. For square finite-size calculations under the replica formalism see [Caracciolo–D’Achille–Malatesta–Sicuro (2017)](https://doi.org/10.1103/PhysRevE.95.052129). [Khandwawala (2014)](https://arxiv.org/abs/1405.1292) studies two-type Poisson trees in the related but different many-to-one model, with every vertex covered and multiplicities allowed on one side; it does not supply the ordered right-optional, left-perfect matching result used here. Coppersmith–Sorkin already gives the exact exponential mean and hence its expansion; the new finite-size term is the law-dependent \(bJ(\rho_m)\). Targeted searches located no exact earlier joint result or selected-cost/stability theorem for the stated rectangular one-to-one model. This draft's proof treats limiting aspect ratio strictly between 0 and 1; the balanced square is handled in the separate earlier draft. No CLT or higher terms are asserted.
