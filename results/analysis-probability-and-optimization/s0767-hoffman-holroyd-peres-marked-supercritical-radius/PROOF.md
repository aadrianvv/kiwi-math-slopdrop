# Exponential supercritical allocation tails with arbitrary iid appetites

Research draft, 18 December 2026. This is the marked companion to the constant-appetite resolution of [Hoffman–Holroyd–Peres, 2009, Open Problem (iv)](https://arxiv.org/pdf/math/0507324#page=29). For genuinely random appetites, [Díaz–Pachón, *J. Theoret. Probab.* 25 (2012), 77–91, Theorem 2.2 and §4](https://arxiv.org/pdf/0911.1429#page=6) obtained a polynomial upper bound on the supercritical **site** distance assuming finite variance, in particular its moments below \(d\). His Theorem 2.3 on the territory radius is **subcritical**, not the estimate here. The new marked result also holds at infinite mean, without any exponential moment or variance assumption. The key is to truncate the capacities from below, compare explicitly with finite-box allocations, and charge only a **lower** deviation of capacity.

**Theorem.** Let \(\Xi\) be a homogeneous Poisson process of intensity \(\lambda>0\) in \(\mathbb R^d\), \(d\ge1\), with iid independent appetites \(A_\xi\) distributed as \(0\le A<\infty\) almost surely. Suppose \(\lambda\mathbb EA>1\), allowing \(\mathbb EA=\infty\). Use the usual stable Gale–Shapley allocation \(\psi\) with these capacities. Put \(X=|0-\psi(0)|\), using infinity at an unclaimed site, and
\[
 R(\xi)=\mathop{\rm ess\,sup}_{\psi(y)=\xi}|y-\xi|,
\]
with zero for an empty territory up to null sets. Under marked Palm probability let \(R^*=R(0)\). For suitable positive constants \(c,C,c',C'\) and all large \(r\),
\[
 e^{-Cr^d}\le\mathbb P(X>r)\le C'e^{-c r^d},\qquad
 e^{-Cr^d}\le\mathbb P^*(R^*>r)\le C'e^{-c' r^d}.
\]
Almost surely the maximum of \(R(\xi)\) over \(\xi\in\Xi\cap[-L,L]^d\) is eventually bounded above and below by positive constant multiples of \((\log L)^{1/d}\). All statements are at fixed supercritical parameters, not at criticality or on the subcritical side.

## 1. Comparison with finite boxes

We include the comparison needed for arbitrary marks. Site-proposing Gale–Shapley is defined by applicants visiting their nearest not-yet-rejecting center, which holds its nearest applicant mass up to capacity. The cut radius is nonincreasing in the round number, since held sites reapply; when the previous cutoff is finite, the full held mass sits at distances no larger than that cutoff. Thus the same cutoff can be computed from **all distinct applications received through that round**: already rejected applicants are outside the new cutoff. Distance spheres have Lebesgue measure zero. Take cutoff zero and reject all applicants for zero capacity. Sites lying on the countably many tie or cutoff spheres can be ignored. A final territory has at most its capacity by Fatou. If a site was rejected, the final territory of the rejecting center is sated and no farther than the rejected site's distance: from that finite-cutoff round onward all held masses equal capacity and lie in the same bounded ball, so dominated convergence gives the assertion. The latter observation gives stability. This is the usual algorithm, also described for marked capacities in [Díaz–Pachón, *Percolation for the stable marriage …*, §1](https://arxiv.org/pdf/0909.5325#page=2).

Compare system 1 with system 2 having all the centers of system 1 and possibly additional centers, and having no smaller capacities at the common centers. By induction, every rejection at a common center in system 2 by round \(n\) occurs in system 1 by that round. In fact if a site applies to a common center \(\xi\) in round \(n\) in system 2, all closer common centers already rejected it there, and hence in system 1 by induction. Consequently the site has either already applied to \(\xi\) in system 1, or applies there in the current round. The cumulative applicant set at \(\xi\) in system 2 is therefore contained in that in system 1. Its capacity is no smaller, so its cutoff is no smaller. This proves the rejection induction, off a null set, and gives
\[
 |\psi_2(x)-x|\le |\psi_1(x)-x|\quad\text{for a.e. }x,
 \tag{1}
\]
taking distance infinity when unclaimed. Indeed a site cannot pass to a farther center in system 2 without being rejected by its assigned system-1 center.

Fix \(M<\infty\) with \(m:=\lambda\mathbb E(A\wedge M)>1\), possible also at infinite mean. Let \(\psi_Q^{M}\) use only the centers in a bounded box or ball \(Q\), with capacities \(A_\xi\wedge M\), while sites are still **all of** \(\mathbb R^d\). Along increasing bounded sets that exhaust space, (1) makes the distances nonincreasing. When finite, the assignments are eventually constant because a locally finite configuration has only finitely many closer centers. A site without a finite limit assignment is unclaimed throughout. The pointwise limit allocation is stable: if a site \(x\) would prefer a center \(\xi\) to its limiting assignment, then for all large indices it prefers \(\xi\) at the finite step. Stability there forces the territory of \(\xi\) to be sated and contained, modulo null sets, in the closed ball \(B[\xi,|x-\xi|]\). Dominated convergence of the pointwise territory indicators in that finite ball gives the same two facts for the limit, so \(\xi\) does not covet \(x\). The limiting territories otherwise still satisfy the capacity inequalities by Fatou. This argument compares countably many stable allocations on their jointly full-measure set. The limit is translation-equivariant since any two increasing compact exhaustions are cofinal for the monotone comparisons (1).

This stationary, ergodic limit with capacities \(A\wedge M\) claims almost all sites. Otherwise translation ergodicity produces unclaimed sites almost surely, and then stability forces every center to be sated. Mass transport then gives claimed fraction \(m>1\), impossible: the site measure sent per unit volume is at most \(1\), whereas all centers in a unit cube would receive total mean capacity \(m\). The mass-transport equality applies to nonnegative transfer from a Borel site to its assigned center and follows from stationarity by partitioning space into translated unit cubes. In particular
\[
 \mathbb P\big(\psi_{B(0,s)}^M(0)\text{ is unclaimed}\big)\longrightarrow0 .
 \tag{2}
\]
For point evaluation one may use the usual equivariant representatives modulo null sets. More explicitly, the comparison/exhaustion argument for a.e. \(x\) concerns all deterministic exhaustions after the countable fixed exhaustion is given: arbitrary finite restrictions are bracketed by it. Apply it to \(B(x,s)\) for each \(x\) and then use translation invariance and Fubini to obtain (2). The finite restriction, with \(\infty\) at unclaimed sites, is always evaluated away from its countably many null spheres. Those spheres for the scan \(x\mapsto B(x,s)\) also cause no issue with (2): for each fixed configuration and almost every \(x\), finite \(B(x,s)\) has only countably many possible center subsets as \(x,s\) vary (finite subsets of a countable set), so we can remove their exceptional spheres once.

For a cube \(Q\), let
\[
 Y_Q=\big|\{x\in Q: |\psi^M_Q(x)-x|\ge \operatorname{dist}(x,\partial Q)\}\big|.
\]
It is measurable in the capped marked points **inside \(Q\) alone**, bounded by \(|Q|\), and independent for disjoint cubes. For \(x\) at distance \(>s\) from the boundary, if \(\psi^M_{B(x,s)}(x)\) is claimed then its distance is less than \(s\), so by (1) it does not count in \(Y_Q\). Equation (2), first choosing \(s\) and then the cube side large, gives
\[
 \mathbb E Y_Q/|Q|\longrightarrow0
\]
as the cube side increases. Most importantly, if \(x\) does not count in \(Y_Q\), (1) against the full allocation with the **original** capacities gives distance \(<\operatorname{dist}(x,\partial Q)\), so its assigned center lies inside \(Q\). No statement about coincident labels under an unspecified outside configuration is used. Also the full system claims a.e. by comparison to the exhausting capped allocations. This argument makes zero marks harmless without discarding positive intensity, and does not need uniqueness beyond the standard stable site-proposing representative.

## 2. A local distance bound with exponential error

Write \(v=|B(z,r)|\) and take \(0<\varepsilon\le(m-1)/8\). Tile space by cubes of a fixed side chosen sufficiently large that \(\mathbb EY_Q/|Q|\le\varepsilon/3^d\). Use cubes fully contained in \(B(z,3r)\setminus B(z,r)\). Their uncovered shell volume, confined near the two spherical boundaries by a constant depending on cube size, is at most \(\varepsilon v\) for large \(r\). Thus the sum of their expected \(Y_Q\)'s is at most \(\varepsilon v\), and bounded independent-variable Hoeffding gives
\[
 \mathbb P\Big(\sum_Q Y_Q>2\varepsilon v\Big)\le C_1e^{-c_1v}.
\]
The inner sum of capped capacities \(C(z,r)=\sum_{\xi\in B(z,r)}(A_\xi\wedge M)\) satisfies
\[
 \mathbb E e^{-t C(z,r)}
 =\exp\{\lambda v(\mathbb E e^{-t(A\wedge M)}-1)\}.
\]
Taking \(t>0\) small enough using its derivative \(-m\) in the exponent per unit volume gives \(\mathbb P(C(z,r)<(m-\varepsilon)v)\le e^{-c_2 v}\). This is the lower-deviation direction; it requires no positive exponential moment in the original marks.

On the two good events, the total site volume in \(B(z,3r)\) allocated to centers inside \(B(z,r)\) is at most \(v+\varepsilon v+2\varepsilon v\): the only possible contributing shell sites belong to uncovered space or to the sets counted by \(Y_Q\). This is less than \((m-\varepsilon)v\), and hence less than their total original capacity. Some inner center \(\xi\) either is unsated or owns a positive volume of sites outside \(B(z,3r)\). It covets every site in \(B(z,r/2)\): distances there are \(\le 3r/2\) from \(\xi\), while any allocated site outside the outer ball is at distance at least \(2r\). Stability gives, off the exceptional null set,
\[
 |\psi(y)-y|\le 3r/2\quad\text{throughout }B(z,r/2). \tag{3}
\]
This uniform local assertion fails with probability at most \(Ce^{-cr^d}\). For the typical-site upper bound integrate the indicator of failure of the distance cutoff over a fixed unit-volume ball about zero and use stationarity; (3) then bounds its expectation for all large \(r\). The site lower bound follows from the absence of centers in \(B(0,r)\).

For the center upper bound fix a unit cube \(U\) near zero and a large \(s\). At each scale \(s_j=2^j s\), cover \(s_j\le|y|\le2s_j\) by a fixed number depending only on \(d\) of balls of radius \(s_j/8\). Apply (3) to those balls with its parameter \(r=s_j/4\). The result, simultaneously on all shells except on an event \(E\) of probability \(Ce^{-c s^d}\), is that the assignment distance at almost every such \(y\) is \(\le3s_j/8\). This is smaller than its distance to any \(\xi\in U\). Hence, outside \(E\), no center of \(U\) can have essential radius greater than \(s+\sup_{x\in U}|x|\). By marked Mecke and Cauchy–Schwarz,
\[
 \lambda |U|\,\mathbb P^*(R^*>s+\sup_{x\in U}|x|)
 \le \mathbb E[\Xi(U)\mathbf1_E]
 \le (\mathbb E\Xi(U)^2\,\mathbb P(E))^{1/2}.
\]
This obtains the Palm bound directly, without presuming that adding a marked center preserves (3).

## 3. Large-radius traps and maxima

Choose \(a_0>0\) with \(\mathbb P(A\ge a_0)>0\). Require enough such centers in \(B(z,r)\) that their total capacity exceeds \(|B(z,6r)|\), and no center in \(B(z,9r)\setminus B(z,r)\). The thinned Poisson count and the void event are independent. For example, requiring the thinned count to equal \(\lfloor |B(z,6r)|/a_0\rfloor+1\) has probability at least \(e^{-C r^d}\) for large \(r\), by its Poisson atom formula. The void probability is also exponential in \(r^d\).

Some inner center then has an appetite deficit inside \(B(z,6r)\) and hence covets every site in the shell \(2r<|y-z|<3r\). It is strictly closer than any center outside \(B(z,9r)\). Stability and the void show that almost all this shell is assigned to centers in \(B(z,r)\), all at distance \(>r\) from those sites. At least one of the finitely many inner centers has essential radius \(>r\). Mecke turns the probability of this event into a lower bound on \(\lambda |B(z,r)|\,\mathbb P^*(R^*>r)\), and the volume factor is absorbed in the exponential constant.

Finally apply the upper bound by Mecke on dyadic boxes \([-L,L]^d\), with \(r\) a sufficiently large multiple of \((\log L)^{1/d}\); the failure probabilities are summable. For the reverse bound pack \(\asymp (L/r)^d\) disjoint trap balls of radius \(9r\) inside the box, and take \(r\) a sufficiently small multiple of \((\log L)^{1/d}\). The independent trap events make the probability that every trap fails summable along dyadic \(L\). Borel–Cantelli and monotonicity between dyadic sizes give the asserted maximum bounds.
