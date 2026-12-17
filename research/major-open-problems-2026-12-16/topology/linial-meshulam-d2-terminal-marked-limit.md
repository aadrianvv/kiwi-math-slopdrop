# An exact last-torsion CDF on the high-density part of the dimension-two process

**Theorem.** Give the potential triangles independent uniform birth marks, let \(p_{\rm last}\) be the supremum of parameters with nonzero integral \(H_1\) torsion, and let \(c\ge17\) be fixed. Write \(t(u)\) for the small root of \(t=e^{-u(1-t)^2}\), \(z(u)=ut(u)(1-t(u))\), and
\[
  \mathcal L(z)=\frac12\left(\operatorname{atanh}\frac z{1-z}
                                  -\frac z{1-z}
                                  -\frac13\left(\frac z{1-z}\right)^3\right)
                      +\frac{z^6}{6(1-z)^3}.
\]
Thus \(\mathcal L(z)=\sum_\Sigma z^{r(\Sigma)}/|\operatorname{Aut}\Sigma|\) is the naked-core series of the [fixed-density Poisson-rank paper](linial-meshulam-d2-poisson-rank.md). Then
\[
  \lim_{n\to\infty}\Pr(np_{\rm last}\le c)
   =\exp[-\Xi(c)],\qquad
  \Xi(c)=\int_c^\infty
      \frac{(1-t(u))^2}{1-2z(u)} z(u)\,\mathcal L'(z(u))\,du.      \tag{1}
\]
This determines the last-time distribution on the stated late range, not its CDF below 17 or a law for the onset burst. It further gives
\[
  \Xi(c)=\tfrac12\int_c^\infty u^5e^{-5u}\,du+O(c^6e^{-6c})
        =\frac{c^5e^{-5c}}{10}+\tfrac12\int_c^\infty u^4e^{-5u}\,du
                 +O(c^6e^{-6c}),
\]
agreeing with the independent large-density squeeze. Only last-time convergence is claimed here, not a process-topology result for the full rank path.

The inputs are the uniform high-density elementary-2 and two-mark support bounds, strict seed classification, finite-root portability and integral blocker/rational-filling lemmas of the d2 fixed-density Poisson-rank proof. The new points are retaining birth marks in those local limits and squeezing **existence at an arbitrary time** between an upper local interval test and lower tests on deterministic grids. There is no conditional claim about rational-shadow locality at a selected random time.

## 1. Local marked intervals on a bounded macroscopic range

Fix \(17\le c<C<\infty\), a maximum seed size \(M\), private wave size \(K\ge M\), and public wave size \(L\). For any prescribed naked core \(\Sigma\) of \(r\le M\) required triangles, consider it only if its required triangles all appear by \(C/n\). Write \(A_n\) for the latest of these marks in scaled density. Suppress these fixed mandatory triangles throughout, not any other triangles. At every \(u\le C\) take the portability flags of the old private and public core roots in the corresponding auxiliary sample. For each root \(P_K\) and \(P_L\) are decreasing with \(u\): when columns are deleted, keep the connected component through the specified row of its existing portable wave. Its sampled triangles still touch it in exactly two rows and the row cap does not grow. Thus the local proxy for this core is active on the interval
\[
 [\max(A_n,V_{n,L}),\ U_{n,K}),
\]
clipped to \([c,C]\), where \(U_{n,K}\) is the first time any private \(P_K\) flag fails and \(V_{n,L}\) the first time every public \(P_L\) flag has failed. Thresholds not yet reached by \(C\) are treated as \(+\infty\). Ties at a prescribed \(u\) have probability zero.

Keep the local incidence balls at the upper sample \(Y(C/n)\) with the prescribed cores suppressed. With fixed \(K,L,M\), a fixed finite radius suffices to determine the flags for **all** earlier samples by retaining only triangles with marks at most the test parameter. Cap the balls first. Conditional on a fixed vertex-disjoint tuple having all mandatory columns by \(C/n\), its remaining face marks are untouched. The bounded explorations have independent Poisson 2-tree limits, with the top children born at independent uniform \([0,C]\) marks given the upper-count shape. One can equivalently give each row's top children a rate-one Poisson birth process on that interval. The prescribed mandatory marks are independent uniform \([0,C]\), independent of the balls. Finite queries miss only a bounded set of fixed erased triangles and the probability of repeated discovered labels or of completing a fresh child with an additional reserved old label goes to zero. Increasing the cap treats the uncapped finite-radius balls. The same no-collision event separates entire private balls of radius \(2M+O(1)\) from public-wave balls of radius \(2L+O(1)\), irrespective of which bounded private restoration one would select at an intermediate time.

For a root in the limiting marked tree, the size-\(K\) survival time \(D_K\) has \(\Pr(D_K>u)=t_K(u)\). The fixed-cap time law follows directly from the continuous birth marks in its ball; after the cap is removed no finite fixed \(u\) is an atom. One can couple all cutoffs on the same marked trees. Then \(D_K\) increases to a threshold \(D\) with survival \(t(u)\) for \(u\in[c,C]\); for example on this range \(t\) is continuous (indeed analytic) by the stable small root with \(2ut(1-t)<1\). Root thresholds in distinct limiting trees are independent. In particular as \(K,L\to\infty\), the private and public endpoints tend to
\[
             U=\min_{1\le i\le r}D_i^{\rm priv},\qquad
             V=\max_{1\le i\le r}D_i^{\rm pub}.
\]
On the finite interval the independent thresholds are continuous at finite endpoints, and equality of a finite activation and a finite death has probability zero. The same holds for mandatory completion \(A\), the maximum of \(r\) independent uniforms on \([0,C]\). Consequently proxy intersection events and finite-grid tests converge as the cutoffs grow. This use only compares times in the finite interval; a root surviving to \(C\) simply remains censored.

## 2. Poisson proxy counts and the upper/lower squeeze

For fixed cutoffs the number of bounded prescribed cores whose proxy interval intersects \([c,C]\) tends to a Poisson variable. Likewise for those whose proxy interval hits any fixed finite grid there. The factorial-moment proof is the strict-seed proof: every proper required subfamily uses strictly more labels than required faces, so any overlapping distinct present tuple gives \(o(1)\) just by counting required presences by \(C/n\). At the first overlap a full required family cannot sit inside a previously disjoint seed unless identical; later exponents cannot be positive. On vertex-disjoint tuples the bounded marked process tests asymptotically factor. Each type of size \(r\) has present intensity \(C^r/|\operatorname{Aut}\Sigma|\); conditional completion \(A\) has density \(r a^{r-1}/C^r\) on \([0,C]\). This gives the Poisson proxy mean by integrating its interval indicator against \(r a^{r-1}\,da/|\operatorname{Aut}\Sigma|\) and the independent private/public thresholds.

For the **upper bound** on any actual torsion time in \([c,C]\), outside a probability tending to zero as \(M\to\infty\), every minimum detector throughout that interval has size at most \(M\) and is leading. This is the already uniform two-mark and bounded nonleading certificate argument, not a union on state times. Its naked core is present. Every such bounded restoration gives the private \(P_K\) flags in the auxiliary sample when \(K\ge M\). A public \(P_L\) wave at that time would supply the integral lift annihilating the detector. This blocker works for every bounded attachment: all its rows lie in the whole bounded private balls, disjoint from the public-wave balls in the marked upper coupling. Thus the bounded core's proxy interval has to meet \([c,C]\). The no-collision error for **any** of the bounded present cores goes to zero by the finite expected count and their individual Palm estimates; no random time is conditioned on.

For the **lower bound**, fix one finite deterministic mesh of times in \([c,C]\). At a mesh point, any present core whose proxy is active has a finite private restoration and no public \(P_L\) blocker in the suppressed sample at that deterministic density. Apply the fixed-density bounded-root validation with fresh predetermined anchor pairs. For each mesh-point/core Palm experiment, the unforced triangles in the suppressed sample have the ordinary law with the finitely many mandatory faces absent; thus ordinary rational-shadow localization bounds the error for each cone candidate. As usual take the finite number of anchor-pair trials large, and then \(L\) large to union-bound the shadow errors. The proxy uses the same \(L\) for public and auxiliary anchor roots. The meshes and labels are fixed prior to the experiment. After the finite mesh and \(M\) are fixed, the Palm error can be made arbitrarily small and summed over the finite expected number of present bounded cores. A passing test then produces actual torsion at that mesh point. This does not require the truth of validation at other times between mesh points.

Send the cutoffs through the finite-core limits and refine a nested dyadic mesh containing \(c,C\). Any nonempty limiting interval meeting the interior contains a mesh point for some mesh; endpoint-only coincidences of activation with an interval boundary or with death have probability zero. The upper and lower limiting Poisson means therefore agree. Finally \(M\to\infty\) removes the uniform support error and exhausts the positive seed series. Thus the number of qualifying limiting intervals is Poisson with mean given by the independent marks integrated over completion \(0\le a\le C\), and the probability of no actual torsion anywhere in \([c,C]\) converges to the corresponding Poisson zero probability. This conclusion about the event, not equality of paths, is all that is needed.

## 3. Remove the upper cap and evaluate the integral

The independent [d2 large-density tail bound](linial-meshulam-d2-terminal-large-c-tail.md) gives
\(\limsup_n\Pr(np_{\rm last}>C)=O(C^5e^{-5C})\); hence send \(C\to\infty\) in the preceding bounded-range result. The resulting qualifying interval event is \(U>c,\ V<U,\ A<U\). On \(u>c\) the private endpoint has density \(-r t(u)^{r-1}t'(u)\,du\), and the independent public endpoint satisfies \(\Pr(V<u)=(1-t(u))^r\). Integrating completions \(a<u\) costs \(u^r/|\operatorname{Aut}\Sigma|\). Thus the total mean is
\[
 \sum_\Sigma\frac{r}{|\operatorname{Aut}\Sigma|}
     \int_c^\infty z(u)^r\frac{-t'(u)}{t(u)}\,du
   = \int_c^\infty z(u)\mathcal L'(z(u))\frac{-t'(u)}{t(u)}\,du .
\]
All terms are nonnegative. Implicit differentiation gives
\(-t'(u)/t(u)=(1-t(u))^2/[1-2z(u)]\). The integral converges: \(t(u)\le2e^{-u}\) and \(z\mathcal L'(z)=O(z^5)\) uniformly on this range. This proves (1); deterministic \(c/n\) is almost surely not a face birth, so using a strict tail rather than testing its endpoint makes no difference. For comparison with the independently derived tail, \(t(u)=e^{-u}(1+O(ue^{-u}))\) and \(z\mathcal L'(z)=z^5/2+O(z^6)\) give the displayed large-\(c\) expansion by one integration by parts.
**Priority and scope.** [Xu, version 3, Theorem 9.1](https://zenodo.org/records/25005834) gives a positive fixed-density lower bound from protected pentagons, not the last-time distribution. The [fixed-rank result](linial-meshulam-d2-poisson-3-12.md) extends down to 3.12, but that extension is at deterministic density and is not the uniform support estimate used in this marked-time theorem. The exact CDF below 17 is not asserted here.
