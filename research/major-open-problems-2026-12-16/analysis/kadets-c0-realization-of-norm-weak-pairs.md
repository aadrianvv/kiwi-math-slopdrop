# Prescribing both norm and weak Riemann-sum limit sets in \(c_0\)

Proposed proof, 18 December 2026. A general realization theorem accompanying the [negative answer to the Kadets–Kadets \(c_0\) question](kadets-c0-nonconvex-riemann-limit-set.md). All closure below is for the norm topology, unless weak convergence is specified.

**Theorem.** Let \(C\subseteq K\subset c_0\) be nonempty bounded norm-closed sets, with \(C\) star-shaped around \(F\in C\) and \(K\) convex. There is a bounded Borel map \(f:[0,1]\to c_0\) whose norm-limit and weak sequential limit sets of tagged Riemann sums of mesh tending to zero are respectively \(J(C)\) and \(J(K)\), where \(J:c_0\to c_0\) is the isometric embedding on the even coordinates. Its values can be taken finitely supported if \(F\) is finitely supported; there is always such a realization up to isometric translation. In particular every bounded closed star-shaped subset of a finite-dimensional real vector space is realized after a linear embedding, and its weak limit set can be its closed convex hull or a prescribed larger bounded closed convex set.

This generalizes the two-spoke example, not the star-shapedness restriction in [Kadets–Kadets, *Series in Banach Spaces*, Appendix §§2–4 (1997)](https://link.springer.com/content/pdf/bbm:978-3-0348-9196-7/1#page=13). Their older constructions separate two templates in an \(\ell^1\) range and their convexity question explicitly singles out \(c_0\); [Slobodianiuk 2023, p. 2](https://arxiv.org/pdf/2308.03178#page=2) still lists that case as open. The new part is simultaneous sufficiency in \(c_0\). Section 4 gives the familiar necessity of these shape conditions whenever the norm-limit set is nonempty.

## 1. Cells, colors and the measurements

By translating both sets by \(-F\) and adding the constant \(J(F)\) to the finished function, assume \(F=0\). Select countable dense sequences in \(C\) and \(K\), possible since \(c_0\) is separable. At level \(m\), let \(P_m\) be the finite set of colors given by the first \(m\) points of each list, marking the first list as genuine and the second as auxiliary. The labels stay distinct across lists even for an identical point. Write \(x_P\) for the value of color \(P\). Take a truncation \(T_m:c_0\to c_0\) to \(M_m\) coordinates with \(\max_{P\in P_m}\|T_mx_P-x_P\|\le1/m\). A tagged point of color \(P\) has head \(J(T_mx_P)\); the fallback head is zero.

Choose increasing dyadic mesh levels \(L_m\) with cell size \(d_m=2^{-L_m}\). Require \(L_m-L_{m-1}>m+|P_m|\), and require \(8N_{<m}d_m\le\varepsilon_m\), where \(N_{<m}\) is the finite number of preceding special tags and \(\varepsilon_m\downarrow0\). These are compatible by choosing \(L_m\) after all earlier tags. In each level-\((m-1)\) cell allocate equal numbers of fine cells to each of the \(2^{|P_m|}\) subsets \(U\subseteq P_m\); divisibility of the dyadic counts is ensured by the scale gap. The next estimates use the average over all these subsets, not the size of any particular cell class.

Choose \(\eta_m\downarrow0\), with \(0<\eta_m<1/10\). In a cell assigned to \(U\), a color in \(U\) gets two tags, one in each half-cell, at relative positions in \((1/2-\eta_m,1/2-\eta_m/2)\) and \((1/2+\eta_m/2,1/2+\eta_m)\). Each color outside \(U\) gets one tag at relative position in \((1/2-\eta_m/4,1/2+\eta_m/4)\). Take all tags distinct, avoiding the finite set of earlier tags. A pure partition for color \(P\) uses the two half-cells with its respective tags in cells where it has two, and a whole cell tagged at its unique point elsewhere. Denote the weights of this pure partition by \(w_i^P\) on the tags \(i\) of color \(P\); their sum is one and their sum within every cell equals \(d_m\).

All remaining coordinates used by the construction are on the odd positions in \(c_0\). For each \(m\) introduce these finite collections of tests:

* For each union \(D\) of level-\(m\) dyadic cells, the cutoff coordinate \((m,D)\) equals \(|D|-\mathbf1_D(t)\) at every special tag of level at least \(m\), and zero at other points.
* For every choice of independent signs \(\epsilon_i\in\{-1,1\}\) across **all** tags of level \(m\), the sign coordinate at \(i\) of color \(P\) is \(\epsilon_i-\sum_{j\text{ of color }P}w_j^P\epsilon_j\). It is zero at all points off level \(m\).

* An auxiliary marker at level \(m\) has value \(1\) on the auxiliary-colored tags of level \(m\), and zero everywhere else.

Each tag has only the finitely many test coordinates from its own or earlier levels. Values are bounded (all tests at most two) and Borel because only a countable set of points differs from the fallback. Each pure partition has every cutoff and sign test zero: the sign subtraction centers the single color and every active cutoff is a union of older dyadic cells on which the pure tag weights add up to the exact length.

## 2. Two bounds on arbitrary sums

Count intervals by their lengths, allowing the same tag on two adjacent parts if the endpoint convention permits it. Let \(p_m,q_m\) denote the total weights of special tags at levels below \(m\) and at levels at least \(m\), respectively. The union \(D\) of level-\(m\) cells whose closures lie strictly inside the open intervals of old tags has \(|D|\ge p_m-\varepsilon_m\): there are at most \(2N_{<m}\) such intervals, each losing at most four cell lengths. It contains no later tag, since such a tag lies in a different interval. Thus some cutoff coordinate is at least \((p_m-\varepsilon_m)q_m\).

At a fixed level \(m\), let \(\ell_i\) be the actual weight of tag \(i\), and \(u_P=\sum_{i\text{ of color }P}\ell_i\). The supremum over its sign coordinates is exactly the total discrepancy
\[
 E_m=\sum_P\sum_{i\text{ of color }P}|\ell_i-u_P w_i^P|,
 \tag{1}
\]
by choosing each tag's sign independently. For each subset \(U\subseteq P_m\) write \(u_-=\sum_{P\in U}u_P\), \(u_+=\sum_{P\notin U}u_P\), and \(s=u_-+u_+\), independent of \(U\). In a cell assigned to \(U\), if at least one of the left and right clusters has no used tag of the first group, that cluster contributes at least \(u_-d_m/2\) to (1). Otherwise all intervals tagged at the center-cluster points are contained between a used left tag and a used right tag: distinct intervals have ordered interiors, and may share only their endpoints. Consequently their total length is at most \(2\eta_m d_m\), even if some endpoint tag is used twice. The center-cluster discrepancy is at least \((u_+-2\eta_m)d_m\). Summing over the cells and averaging over the uniform random subset \(U\) gives
\[
 E_m\ge\mathbb E_U\min(u_-/2,u_+-2\eta_m)
 \ge \frac{\mathbb E_U[u_-u_+]}{2s}-2\eta_m
 =\frac{s}{8}\left(1-\sum_P (u_P/s)^2\right)-2\eta_m \quad (s>0).
 \tag{2}
\]
The middle inequality uses \(\min(x/2,y)\ge xy/(2(x+y))\). The expectation counts each ordered pair of distinct colors with probability \(1/4\). Thus if \(s\) stays bounded below and \(E_m,\eta_m\to0\), some color has \(u_P/s\to1\), since \(\sum_P(u_P/s)^2\le\max_P u_P/s\). There is no error proportional to the number of colors.

## 3. Limits

In every sequence of meshes tending to zero, the weighted empirical measure of all tags converges weakly to Lebesgue measure, by the modulus of continuity of a continuous scalar test function. Extract a subsequence so that its special-tag part converges weakly to a measure \(\beta\le dt\), of mass \(\lambda\). If the vector sums have a norm or weak limit in \(c_0\), every fixed sign coordinate of the limit is zero because it is supported at finitely many tags. Each fixed auxiliary marker has limit zero for the same reason. Each fixed cutoff \((m,D)\) converges to \(\lambda|D|-\beta(D)\): the removed old tags have negligible total weights and the interval endpoints in \(D\) are null for \(\beta\). The same \(D\) occurs at every later level; since the limiting vector lies in \(c_0\), that repeated value is zero. Thus in either topology every limiting test coordinate is zero.

For a norm limit, all test coordinates therefore tend to zero uniformly. If \(\lambda=0\), the head tends to zero (the center). If \(\lambda>0\), the cutoff estimate implies that a single level captures weight \(\lambda-o(1)\). Explicitly, for any fixed \(0<e<\lambda/4\) there is eventually no cutoff with both \(p_m,q_m\ge e\): the bounded initial levels have \(p_m\to0\), and at all sufficiently large levels \(\varepsilon_m<e/2\). The first cumulative level reaching \(e\) then captures all but \(2e\) of special mass. Maximizing over the finitely many levels used in each sum, and letting \(e\) decrease, proves the assertion. Any chosen maximizing level tends to infinity because every fixed finite union of levels has finitely many tags.

At the dominant level (1)–(2) imply that one color \(P\in P_m\) carries all but \(o(1)\) of the special mass. It must be genuine: the auxiliary marker at this level would otherwise have value bounded away from zero, whereas norm convergence makes all test coordinates uniformly small. Since \(K\) is bounded and the truncation error at its displayed colors is at most \(1/m\), the head is within \(o(1)\) in norm of \(J(\lambda x_P)\). Each \(\lambda x_P\) belongs to \(C\) by star-shapedness and \(C\) is closed, so the limiting head belongs to \(J(C)\). Conversely, any \(P\in C\) is the limit of heads of pure genuine partitions with colors approximating it, so the norm limit set is exactly \(J(C)\).

Every weak limit has head in \(J(K)\). The head is within a norm error tending to zero of a convex combination of true colors and the fallback: the truncation error is uniformly small at all sufficiently high levels and the total mass in the remaining finite collection of levels vanishes with the mesh. The norm-closed convex set \(K\) is weakly closed. Conversely for any \(x\in K\) take pure auxiliary partitions with colors approximating \(x\). Their heads converge in norm to \(J(x)\), their sign and cutoff coordinates are zero, and their only nonzero test is the single moving auxiliary marker. Bounded coordinatewise convergence in \(c_0\) is weak convergence by its \(\ell^1\) dual. This realizes exactly the stated weak sequential set.

## 4. Necessity of the shape conditions

For any bounded map into \(c_0\), its norm-limit set is bounded and closed (diagonalize mesh and error bounds), and if nonempty it is star-shaped by the Kadets star theorem for separable Banach spaces [1991, pp. 60–67; English proof in the cited 1997 Appendix, p. 131]. It is contained in the weak sequential limit set. For the latter, let \(\pi_j\) be projection on the first \(j\) coordinates and \(I(\pi_j f)\) the finite-dimensional norm-limit set. Then
\[
 I_{\mathrm{weak}}(f)=\bigcap_{j\ge1}\{x\in c_0:\;\pi_jx\in I(\pi_j f)\}.
\]
The forward inclusion is continuity of each finite coordinate projection. Conversely choose mesh tending to zero and approximation error tending to zero in the first \(j\) coordinates, using membership in \(I(\pi_j f)\), and let \(j\to\infty\). Uniform boundedness of the sums implies weak convergence from coordinatewise convergence in \(c_0\). The finite-dimensional sets on the right are norm-closed and convex by the classical [Hartman finite-dimensional convexity theorem (1947)](https://doi.org/10.1093/qmath/os-18.1.124), as stated in the cited Kadets–Kadets Appendix and discussed in Slobodianiuk §1. The intersection is bounded, closed and convex. Thus the theorem realizes every compatible nonempty pair, up to \(J\). It does not characterize which such pairs can be realized without an embedding.

[V. M. Kadets’s 1988 paper](https://www.mathnet.ru/eng/ivm8015) predates the 1997 book formulation: the question at printed p. 46 asks both whether the norm-limit sets are convex for c₀ and whether the norm and weak sets coincide. Theorem 2 at p. 40 already proves weak-limit convexity for Banach spaces containing no isomorphic ℓ¹ and uses finite-dimensional projections. The moving Hilbert marker and ℓ¹ discrepancies in his example on pp. 43–44 also precede our auxiliary-marker device. The result here is the simultaneous realization of arbitrary compatible pairs in c₀, not those antecedents.
