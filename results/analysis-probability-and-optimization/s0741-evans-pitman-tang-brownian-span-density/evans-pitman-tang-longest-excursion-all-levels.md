# The longest complete Brownian excursion across all levels

**Result.** Let \(R\) be the longest complete excursion length across all levels of a standard Brownian motion \(B\) on \([0,1]\), counting both signs. Almost surely the longest length is attained. It equals the largest excursion length of four ordinary reflected processes (forward and reversed, at the running minimum and maximum). Its law is absolutely continuous on \([0,1]\); equation (4) below gives a density as a single integral using ordinary stopped Brownian motion, an independent three-dimensional radial Brownian bridge, and independent Brownian continuation. No input law of an all-level extremum is used in the integral. In particular there is a version \(p_R\) with, for \(0<u<1\),
\[
0\le p_R(u)\le \frac{4\sqrt{1-u}}{\pi u^{3/2}},\qquad
p_R(u)=\frac{4\sqrt{1-u}}{\pi u^{3/2}}
       \left[1+O\!\left(e^{-c/\sqrt{1-u}}\right)\right]\quad(u\uparrow1).
\tag{1}
\]
Consequently
\[
 {\mathbb P}(R>1-\epsilon)\sim\frac{8}{3\pi}\epsilon^{3/2}.
\]
For positive excursions alone there is also a one-dimensional Poisson–Dirichlet mixture CDF, (6).

**Scope and priority.** [Evans–Pitman–Tang, *The spans in Brownian motion*, AIHP 53 (2017), pp. 1119–1120, Open Problem 3.6](https://www.columbia.edu/~wt2319/Spans.pdf#page=12) explicitly asks whether \(R\) is diffuse and absolutely continuous, and for its Radon–Nikodym derivative, together with separate questions about other span statistics \(S_1,T_1\). The present theorem answers the \(R\) clauses and gives a probabilistic density formula rather than an elementary closed form. This theorem does not settle the \(S_1,T_1\) questions or the finite-component question. A [companion](evans-pitman-tang-first-missing-span-diffuse.md) proves the \(T_1\) diffuseness clause, but not absolute continuity. The same primary text already gives the law for the longest complete excursion from the **fixed** level zero using Lévy's last-zero decomposition and the [Pitman–Yor Poisson–Dirichlet law](https://doi.org/10.1214/aop/1024404422); those are not new. The point-process description and duration-conditioned Bessel-bridge law are classical, with the normalization recorded, e.g., in [Perman–Wellner, *An excursion approach to maxima of the Brownian bridge*, §2](https://pmc.ncbi.nlm.nih.gov/articles/PMC4847753/). Targeted searches found no exact all-level reduction or density result. Independently checked internally; not externally refereed.

## 1. Four record processes suffice

A positive complete excursion at level \(a\) is an interval \((s,t)\) with \(B_s=B_t=a\) and \(B_v>a\) for \(s<v<t\). Its negative analogue reverses the inequality. Use \(B^\leftarrow_v=B_{1-v}-B_1\). The four record processes are
\[
 D_\pm(v)=\pm B_v-\min_{0\le w\le v}(\pm B_w),\qquad
 D^\leftarrow_\pm(v)=\pm B^\leftarrow_v-\min_{0\le w\le v}(\pm B^\leftarrow_w).
\tag{2}
\]
In any such process, a complete interval is a component of its positive set with both endpoints at zeros in \([0,1]\), not the final unfinished component. Each complete interval of \(D_+\) gives a positive excursion of \(B\) at some level because the running minimum is constant throughout it. The other three have the corresponding interpretations, with reversed times when appropriate.

For the converse maximize \(t-s\) on the compact set of **weak** positive excursions, allowing \(B_v\ge B_s=B_t\) on the whole interval, and likewise for the negative sign. Compactness follows directly by continuity under convergent interval endpoints. The maxima are nonzero almost surely: Brownian motion has an interior maximum and an interior minimum on a fixed nontrivial deterministic subinterval, since at its endpoints the appropriate one-sided Brownian increments oscillate. A level strictly between the maximum and both endpoint values gives a genuine positive excursion, and the negative sign is symmetric.

If a maximizing positive weak excursion has both an earlier and a later point strictly below \(a=B_s\), choose \(a'<a\) above those two values. The last hit of \(a'\) before \(s\) and first hit after \(t\) enclose a strictly longer excursion, a contradiction. Thus either there is no earlier value below \(a\), or there is no later value below \(a\). In the first case \(s\) is a forward record minimum time (allowing a tie at the running minimum); in the other case \(t\) is a record for the reversed path. Any interior hit of \(a\) would be a local minimum. It would tie the local minimum at the record endpoint if that endpoint is interior, or tie \(B_0\) or \(B_1\) otherwise. Almost surely there are no such ties. Indeed distinct local minima can be enclosed in ordered, disjoint deterministic rational intervals with positive gap on which they are respective minimum points; equality of the two interval minima is null by conditioning on all increments except the nondegenerate independent Gaussian increment in the gap. A local minimum cannot have level \(B_0\) by the same Gaussian start increment before its rational interval, and the \(B_1\) case follows by time reversal. This also applies to maxima. Consequently the maximizing weak excursion is strict and is counted in (2). This proves the asserted maximum representation and \(0<R<1\) almost surely, the latter upper inequality following from \(B_1\ne B_0\).

We will also use a deterministic separation: two different positive excursion intervals are disjoint or nested, as follows by comparing their levels and viewing them as components of superlevel sets. If one is a forward-record excursion and the other reversed-record, nesting is impossible. If the forward one were inside the reversed one, the latter's lower level at its earlier endpoint would contradict the forward record; the other nesting contradicts the reversed record in the same way. Intervals of the same level cannot overlap unless identical. A positive interval counted in both directions would have both endpoints at the global minimum, which is almost surely unique; likewise for negative intervals. Thus two distinct same-sign record excursions of length greater than \(1/2\) are impossible.

## 2. Excursion compensation and the density formula

Use the running-minimum regulator \(\ell=-\min_{0\le v\le t}B_v\) as local-time clock for \(D_+\). Its inverse is the Brownian first-passage subordinator with Laplace exponent \(\sqrt{2\lambda}\), so excursion lifetimes have intensity
\[
 da\,n(du)=da\,\frac{du}{\sqrt{2\pi}\,u^{3/2}}
\]
in regulator time \(a\). This normalization also follows from Lévy's identity in law of \((D_+,-\min B)\) with \((|B|,L^0(B))\) for Tanaka local time. Conditionally on lifetime \(u\), the positive excursion mark \(e_u\) is the Euclidean norm of three independent standard Brownian bridges of length \(u\) from zero to zero. The marked process in regulator time is Poisson. If \(H_a\) is the first passage of standard Brownian motion \(W\) to \(-a\), then
\[
 \int_0^\infty {\mathbb P}(H_a\le v)\,da
   ={\mathbb E}\left[-\min_{0\le s\le v}W_s\right]=\sqrt{2v/\pi}.
\]
In particular the expected counting measure of forward positive **completed** excursion lengths before time 1 is
\[
 \nu(du)=\frac{\sqrt{1-u}}{\pi u^{3/2}}\,du,\qquad 0<u<1.
\tag{3}
\]
The same holds in all four directions. Since \(R\) is one of their lengths, the absolute continuity and first bound in (1) follow already from (3).

For an exact density, introduce an independent \(e_u\) and an independent standard Brownian motion \(V\), both independent of \(W\). On \(H_a\le1-u\), let \(Y^{a,u}\) be the following path on \([0,1]\): run \(W\) until \(H_a\); insert the path \(-a+e_u(v)\), \(0\le v\le u\); continue with \(-a+V_v\) for the remaining time. The number \(N_u(Y)\) counts, with multiplicity across the four processes in (2) formed from \(Y\), their complete excursion intervals with length exactly \(u\). Let \(\omega_u(Y)\) be zero if one of these four processes has a complete interval of length strictly larger than \(u\), and otherwise \(1/N_u(Y)\) if \(N_u(Y)>0\) (zero if none). For the splice \(N_u\ge1\) because the inserted interval is a complete excursion of the forward reflection at the running minimum. Define the integrand as zero on \(H_a>1-u\). Then a density version is
\[
 \boxed{\displaystyle
 p_R(u)=\frac{4}{\sqrt{2\pi}\,u^{3/2}}
      \int_0^\infty
       {\mathbb E}\!\left[{\bf 1}_{\{H_a\le1-u\}}\omega_u(Y^{a,u})\right]\,da .}
\tag{4}
\]
Thus the weight uses only excursions of four one-sided record processes on an explicitly sampled splice, not a test over all levels. All the excursion counts are measurable by identifying components of the open positive set through interior rational times. They are finite for lengths bounded below by a positive threshold.

To verify (4), sum the weight \(\omega_u\) over all four types of complete intervals whose \(u\) lies in a given Borel set bounded away from zero. On an ordinary Brownian path the sum is exactly the indicator that \(R\) lies in that set, including possible ties. Brownian sign change and time reversal give equal expectations from the four types. For forward positive intervals apply the Poisson Mecke formula in regulator time to the full marked excursion process, with no predictability restriction on the test using the inserted configuration. At a deterministic \(a>0\) the original process has no jump there; its chronological beginning at regulator \(a\) is the first passage \(H_a\). Inserting the independent mark of length \(u\) delays the future by \(u\) while the regulator remains \(a\) on the inserted interval. The reflected path and its regulator reconstruct the original Brownian path as \(D_+-\ell\). Before insertion this reconstruction up to \(H_a\) is a stopped Brownian path; after \(H_a\) the original Brownian increments are independent by the strong Markov property. Thus the inserted law is exactly the displayed splice, with completion before 1 precisely \(H_a+u\le1\). This proves (4) by measurable integration, then all Borel sets by exhaustion. In particular no independence of the four directional maxima is asserted.

## 3. Sharp density at the right endpoint

Write \(\epsilon=1-u\) and take \(u>3/4\). In the splice of (4) with \(H_a=s<\epsilon\), the inserted interval is positive. It cannot be counted again in reverse, because after completion the fresh Brownian continuation dips strictly below its level within the remaining positive time. The case \(H_a=\epsilon\) is null for each \(a>0\). Also no different positive record interval of length at least \(u\) is possible: the same-sign separation above is deterministic whenever the inserted interval is not counted in both directions (more directly, the forward/reverse different intervals must be disjoint). So the weight in (4) equals one except possibly if there is a **negative** record interval of length at least \(u\).

Let \(s'\) be that interval's left endpoint. It satisfies \(s'\le\epsilon\), and its right endpoint is at least \(1-\epsilon\). In the entire central third \(s+[u/3,2u/3]\subset[\epsilon,1-\epsilon]\) of the inserted interval, the positive excursion height is below the opposite interval's level minus the inserted baseline. If \(s'<s\), this level difference is at most \(2\sup_{0\le v\le s}|W_v|\). If \(s'\ge s\), it is at most \(\sup_{0\le v\le\epsilon}e_u(v)\). Thus with \(h=\epsilon^{1/4}\), an opposite competitor implies at least one of
\[
 \sup_{v\le H_a}|W_v|>h/2,\qquad
 \sup_{v\le\epsilon}e_u(v)>h,\qquad
 \sup_{u/3\le v\le2u/3}e_u(v)\le h .
\tag{5}
\]
The first event integrated over \(a\) with \(H_a\le\epsilon\) is bounded by
\[
 {\mathbb E}\!\left[\left(-\min_{v\le\epsilon}W_v\right)
           {\bf1}_{\{\sup_{v\le\epsilon}|W_v|>h/2\}}\right]
 \le C\sqrt{\epsilon}\,e^{-c/\sqrt{\epsilon}},
\]
by Cauchy–Schwarz and the reflection principle. Both mark events in (5) have probabilities \(O(e^{-c/\sqrt\epsilon})\), uniformly as \(u\uparrow1\). For the first mark event, each of the three bridge coordinates up to \(\epsilon\) has density bounded by \(\sqrt{u/(u-\epsilon)}\) relative to ordinary Brownian motion on that time segment. A union bound and reflection give \(Ce^{-ch^2/\epsilon}\). For the second, already one coordinate must stay in \([-h,h]\) on \([u/3,2u/3]\); up to \(2u/3\) its bridge law is dominated by \(\sqrt3\) times Brownian motion. At steps of length \(h^2\), conditional on any previous position in that interval, the next Brownian value stays in it with probability at most \({\mathbb P}(|Z|\le1)<1\) for standard normal \(Z\). This gives \(Ce^{-c/h^2}\). By independence of the mark and stopped past, the integrals of these two probabilities with \(H_a\le\epsilon\) cost at most \(C\sqrt{\epsilon}e^{-c/\sqrt\epsilon}\) as well. Compare (4) to the same integral with weight replaced by one, whose value is \(4\nu(du)/du\) by (3). This proves the second bound in (1) and the tail equivalence by integration.

## 4. Exact one-sign distribution

Let \(R^+\) count only positive excursions across all levels; §1 applies separately to that sign. Let \(F_{\rm br}\) be the CDF of the longest ordinary zero excursion of a standard unit Brownian bridge, equivalently that of the largest ranked \({\rm PD}(1/2,1/2)\) component. Then
\[
 {\mathbb P}(R^+\le r)
   =\frac1\pi\int_0^1
       F_{\rm br}(r/q)\,F_{\rm br}(r/(1-q))
       \frac{dq}{\sqrt{q(1-q)}} .
\tag{6}
\]
Indeed let \(Q\) be the time of the global minimum of \(B\). Complete excursions of the forward reflection at the minimum are all before \(Q\), and those of the reversed reflection are in the other half \([Q,1]\) in reversed time. By [Denisov's decomposition, as stated in Pitman (1999)](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/view/48.html), the two pieces seen from the minimum and normalized to unit time and Brownian spatial scale are independent Brownian meanders independent of the arcsine \(Q\). Thus the two reflected maxima divided by \(Q,1-Q\), respectively, are independent functions of independent pieces and independent of \(Q\). Each normalized maximum has the zero-excursion longest-bridge law: the corresponding reflected process has law \(|B|\), whose last zero in that direction is \(Q\) or \(1-Q\), and Lévy's decomposition before that last zero is the scaled Brownian bridge. This proves (6), without using independence between positive and negative maxima.
