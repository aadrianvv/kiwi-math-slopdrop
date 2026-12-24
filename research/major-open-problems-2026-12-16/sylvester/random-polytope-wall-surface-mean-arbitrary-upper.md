# Exact upper mean-scale rate for all 3D polytopes and continuous positive wall densities

This extends [the simple-optimizer upper mean-scale theorem](random-polytope-wall-surface-mean-full-upper.md) using the nonsimple vertex and full longitudinal edge profiles of [the sharp deterministic 3D surface rate](random-polytope-wall-surface-3d-variable.md). We assume exactly the latter's hypotheses: any full-dimensional three-dimensional polytope, with continuous positive wall densities, without simplicity or a density interpolation inequality.

Let \(\rho_*=\max(\max_v\rho_v,\max_E\rho_E^{\rm prof})\) be that theorem's sharp profile efficiency, and \(\kappa_*=1/\rho_*\). Put \(X_n=n(V_2(K)-V_2(Q_n))\), \(M=\log n\). Let \(S_T\) be the independent stationary two-wall angular block, with per-speed-\(2T\) positive pressure \(\Lambda(\theta)\) and upper rate \(I_+(x)\), as in the earlier upper-rate manuscripts.

**Theorem.** In both sampling models:
1. For \(T_n/M\to\infty\), \(T_n/n\to0\) and \(0<\theta<\kappa_*\),
\[
 \lim_n M^{-1}\log\mathbb E[e^{\theta X_n};X_n\le T_n]=\Lambda(\theta).
                                                               \tag{50}
\]
2. For every fixed \(x>0\),
\[
 \lim_n M^{-1}\log\Pr(X_n>xM)
 =-\inf_{0\le y\le x}\{I_+(y)+\kappa_*(x-y)\}
 =-\sup_{0\le\theta<\kappa_*}\{\theta x-\Lambda(\theta)\}.       \tag{51}
\]
3. The untruncated positive pressure equals \(\Lambda(\theta)\) on each sampling model's own open bounded domain \(0<\theta<\Theta_F\) from [the positive-domain theorem](random-polytope-wall-surface-upper-moment-domain.md), where \(\Theta_F\le\kappa_*\). The critical arguments are not asserted.

The proof below supplies the two points not automatic from the previous work: a *weighted* sharp deterministic bound appropriate to an independent exterior envelope, and addition of a sharp longitudinal edge loss without charging core portions twice. In particular no pointwise edge density optimum replaces the longitudinal profile.

## 1. Uniform weighted form of the deterministic 3D inequality

Use the adaptive cut choices and spatial cutoffs \(\chi_n\) of §§2–3 of the simple-optimizer upper theorem, unchanged. Thus \(\chi_n\in[0,1]\), is identically 1 in balls of radii \(c A_v\) about the vertices, is identically 1 far from all vertices beyond distances \(C B_v\), and vanishes on the intervening core boxes. Here \(A_v\ge n^{-1/2+\delta_{\rm mes}}\), \(B_v\le n^{-\delta_{\rm mes}}\), and \({\rm Lip}(\chi_n)\le C/\min_v A_v\), with all parameters fixed while \(n\to\infty\). For any compact convex \(P\subset K\) of small positive old cost \(U(P)\), write
\[
  U_\chi(P)=\int_{\partial K\setminus P}\chi\,d\mu,\qquad
  D_\chi(P)=\frac12\left(\int_{\partial K}\chi\,dS
                               -\int_{\partial P}\chi\,dS\right).
\]
We claim, uniformly over all such cut vectors and all \(P\) with \(U(P)\le C_0M/n\), that
\[
               D_{\chi_n}(P)\le \rho_* U_{\chi_n}(P)+o(U(P)).
                                                               \tag{52}
\]
The case \(U=0\) forces \(P=K\) and can be excluded from this notation. This is stronger than using the unweighted deterministic bound followed by \(U_\chi\le U\), which would give the wrong direction for localizing the old mass.

To prove (52), take an arbitrary such sequence \(P_n\), \(U_n\to0\), and a subsequence realizing the limsup of the normalized difference. Reuse **exactly** the graph blow-ups, cutoffs \(\psi_v,\psi_E\), and fixed-\(\delta_{\rm prof}\) vertex/edge flux field \(z\) in §§2–3 of the deterministic sharp 3D paper, using a fixed relaxed rate \(\rho>\rho_*\). The field is calibrated there at \(\rho\) on the support of the outer test; in the inner windows use its original convex tangent graphs or longitudinal edge profiles. At fixed \(R_1,R_2,\delta_{\rm prof}\), all the vertex cutoff windows have radius \(O(R_1\sqrt{U_n})\), hence fit in the region \(\chi_n=1\) eventually, since \(\sqrt{U_n}/\min A_v=O(\sqrt M\,n^{-\delta_{\rm mes}})\to0\). The edge cutoff windows use a compact axial subinterval of the open edge and normal width \(O(R_2 U_n)\), so they also lie in \(\chi_n=1\) eventually, since \(B_v\to0\). This explains why the original, unweighted **full** profile integrals (including variable densities along an edge) remain the inner limits; one is not taking an arbitrary weighted subinterval of an edge profile.

Replace only the original outer field \((1-\sum\psi_v-\sum\psi_E)z\) by this field multiplied by \(\chi_n\). Its boundary calculation now gives the \(\chi_n\)-weighted outer deficit and old cost. Every former absolute divergence-error bound survives multiplication by a number in \([0,1]\), and the additional derivative costs at most
\[
        C{\rm Lip}(\chi_n)\operatorname{Vol}_3(K\setminus P_n)
            \le C U_n^{3/2}/\min A_v=o(U_n).
\]
The deterministic volume estimate is from (3) of the sharp-rate paper. The inner cutoff deficits and old costs are unchanged because the outer spatial weight is identically one on these windows. Subtracting \(\rho U_{\chi_n}\), dividing by \(U_n\), and taking the fixed-window limits gives the same upper error and limiting sums \(J_v-\rho U_v,\ J_E-\rho U_E\) as in the earlier sharp-rate proof. Joint Fatou gives total finite limiting profile mass at most 1; take \(R_1,R_2\to\infty\) at fixed \(\delta_{\rm prof}\), then \(\delta_{\rm prof}\downarrow0\) as there. Both nondimensional limiting sums are nonpositive by the actual vertex and full longitudinal profile definitions. Thus
\(\limsup (D_{\chi_n}-\rho U_{\chi_n})/U_n\le0\).
Let \(\rho\downarrow\rho_*\), using \(0\le U_{\chi_n}\le U_n\). The subsequence argument proves uniformity in (52). The orders of limits are the original ones: for each fixed profile cutoff let \(n\to\infty\) before expanding the cutoff and before \(\delta_{\rm prof}\downarrow0\), while \(\delta_{\rm mes}>0\) remains fixed. No derivative or continuity bound in a moving edge profile is needed.

## 2. Truncated pressure and the actual upper-tail bound

For the true exterior radial contribution the weighted projection pairing (§2 of the simple upper paper) uses only geometry, not the calibration hypothesis. It gives
\[
      \Delta_{\rm ext}(P)\le
            D_{\chi_n}(P)+{\rm Lip}(\chi_n)\operatorname{Vol}_3(K\setminus P)
\]
on the good radial events: both missing exterior fiber endpoints have weight one; on nonmissing fibers the endpoint error is at least minus Lipschitz constant times lost fiber length. Thus (52) implies \(n\Delta_{\rm ext}\le \rho_* n U_{\chi_n}+o(M)\) on \(U_n=O(M/n)\). This latter event has exponentially small complement of arbitrarily fixed rate on scale \(M\), by the wall vacancy grid. Use the independent exterior envelope of §3 of the simple upper paper to bound \(U_{\chi_n}\le U_{\rm out}\) on the same good events there: near vertices use the size-\(A_v\) wall boxes, while far from all vertices use the wall polygon cut back past every core annulus, then its actual face hull and thin original-edge strips. That argument only uses bounded positive densities; it gives the same vacancy exponent (53) and no interpolation hypothesis, and its exterior inputs are disjoint from the core.

The ideal moment range also extends to \(\theta<\kappa_*\). In the transverse wedge of half \((v,E)\), the perimeter argument of §1 of the simple upper paper bounds the angular surface loss by one half of the two removed ray lengths minus the connecting chord. The corresponding wedge efficiency, with weights \(g_{H_i}(v)\), is at most \(\rho_v\): the elongated-cap lemma of the [transversely simple edges paper](random-polytope-wall-surface-simple-edges.md) realizes every such pair of transverse area ratios in the vertex tangent cone. This use only needs that this **positive-dimensional edge** is transversely simple, which always holds for edges of three-dimensional convex polytopes, even at nonsimple vertices. Equivalently for the two removed ray lengths \(a,b\), the numerator is at most \(2\rho_v(g_{H_1}(v)a+g_{H_2}(v)b)\). Apply the scalar wall moment estimate (42) of the common-domain paper to each ideal single wall as before. Hence \(\log\mathbb E e^{\theta S_T}=O_\theta(T+1)\) for every \(\theta<\kappa_*\).

Finally the unweighted deterministic theorem gives \(\Delta(P)\le(\rho_*+o(1))U(P)\) as \(U(P)\downarrow0\) (either use its direct proof or \(I(s)/s\to1/\rho_*\)). It supplies the truncated moment guard (54) of the simple upper paper at every \(t<\kappa_*\): on fixed sufficiently small \(U\) use the bound with a strict margin; on larger \(U\) use exponentially rare probability at speed \(n\) and the score cutoff \(T_n=o(n)\). Now all other arguments of §4 of the simple upper paper apply verbatim, substituting \(\rho_* U_{\rm out}\) in its independent exterior moment and these extended ideal moments. They include the cut-vector sum, left-zone comparison, omission of small-angle measure, original score cutoff inside the retained-angle Hölder moments, and the two-cutoff independent count sandwich. This proves (50). In particular, truncating Chernoff and using the superexponentially rare event \(X_n>T_n\) gives the upper bound in (51).

## 3. Sharp-profile forcing and addition to the ideal core

Take any \(\eta>0\). By definition of \(\rho_*\) and the realizations in §1 of the deterministic sharp-rate paper, choose either a vertex graph test or a longitudinal edge test with positive efficiency whose cost/deficit ratio is at most \(\kappa_*+\eta\). At every fixed desired extra normalized loss \(sM\), \(s>0\), scale the test to produce a compact convex \(P_n\subset K\) with
\[
        n\Delta(P_n)=sM+o(M),\qquad
        nU(P_n)\le(\kappa_*+\eta)sM+o(M).                    \tag{53}
\]
For a tangent vertex graph replacing the cone only in a bounded set, the deleted region is in a vertex ball of radius \(h=O(\sqrt{M/n})\). Its Hausdorff error is \(O(h)\), also following from the wall-cost bound. Its retained-angle projected losses are outside the central slabs exactly as in §5 of the simple upper paper: any missing projected point has all its preimages in that vertex ball; its radial boundary point is within \(O_\beta(h)\) of the projected vertex. A nonincident edge has a fixed positive support margin here by the retained transverse wedge bound. For an incident edge the \(J\)-bound places axial location within \(O_\beta(h)\) of the endpoint, much smaller than the core scale \(A_v\). No single-plane cut or simple vertex was used in this argument.

For a longitudinal edge test (1) of the deterministic paper, its thickness parameter is \(\xi\asymp M/n\). Its cut is the intersection of finitely many inequalities
\(L_i(x)=t-\beta_i v\ge \xi(a_i u+c_i)\), with \(L_i\ge0\) on all of \(K\) by the edge wedge, and \(L_i(o)>0\) at an interior origin \(o\). The right-side affine functions are bounded on \(K\). Thus a homothetic inner copy of relative radius \(1-C\xi\) lies in \(P_n\), proving its Hausdorff error \(O(\xi)\) and the same bound on all projected radial deficits. The total projected cap loss that could lie in the central slabs of other or the same edge halves is at most \(C\xi\sum_j B_j\), because the normalized radial integrals there range over axial intervals of lengths at most \(B_j\), and the projected radial deficit is \(O(\xi)\) uniformly. After multiplying by \(n\) this is \(o(M)\). In both constructions, the discarded non-retained angles cost at most \(C\omega_\beta n U(P_n)=O(\omega_\beta M)\) by the usual boundary preimage bound. Therefore (53) adds \(sM+o(M)-O(\omega_\beta M)\) outside the central contribution even for a whole-edge sharp profile.

Force vacancy of \(\partial K\setminus P_n\) in the Poisson sample, together with the old useful-left zones used in the deterministic-cut core lower comparison. These are deterministic sets once the test and fixed cuts are chosen; their joint void probability is at least the product of the two named bounds, even if they overlap. Conditional on the void event, the Poisson inputs are precisely the original process restricted to its complement. In particular the disjoint core rectangles may be **thinned** by the cap, but still admit the same from-above coupling to full homogeneous upper-density quadrants. This is the direction required for lower-bounding the actual loss by the ideal core: the actual combination points still embed in the augmented ideal process. The ideal extensions and the coupling can be sampled afresh under this conditional law, so their prescribed ideal marginal laws are unchanged. There is no assumption that a longitudinal deletion is disjoint from the core boxes. The retained central lower comparison from the earlier manuscript therefore applies after the joint forcing, with the same bound from \(\Pr(S_T\text{ is large})\); a superexponentially rare original geometric failure remains negligible even after division by the joint void probability \(e^{-O(M)}\).

Since \(Q_n\subset P_n\), all the exterior projected missing pieces of \(P_n\) are also missing from the actual hull, and are now counted separately from the retained central ideal lower bound. Combining with (53), as in §5 of the simple upper theorem, gives for every \(0\le y\le x\)
\[
 \liminf_n M^{-1}\log\Pr(X_n>xM)\ge
                             -[I_+(y)+\kappa_*(x-y)] .
\]
Use slight strict threshold slacks, \(s>x-y\), then continuity and \(\eta\downarrow0\), \(\beta\downarrow0\) at the end. The endpoint \(y=x\) also follows by the original unforced core comparison. Optimizing and using the same convex infimal convolution duality with linear cost \(\kappa_* s\) as before proves (51) in Poisson size. Its continuous rate and independent Poisson count monotonicity transfer the strict-tail formula to fixed size.

For the last assertion of the theorem, take arbitrarily small test losses of efficiencies approaching \(\rho_*\). Since either deterministic vacancy cost \(F(u)\) has \(F'(0)=1\), these tests show \(\Theta_F\le\kappa_*\) in both models. At each \(\theta<\Theta_F\), the global moment at a correctly chosen larger parameter is \(e^{O(M)}\) by the positive-domain result, so the discarded \(X_n>T_n\) part is negligible by Hölder and the wall vacancy tail. Hence (50) identifies the full open bounded untruncated pressure interval, with the differing macroscopic cutoff domains still as stated in the positive-domain paper. \(\square\)

**Scope.** The spatial annuli are only a test weight against the deterministic profile compactification, and are identically one on its fixed inner windows in its limit order. This avoids assigning a pointwise optimum at a longitudinal density trough. This paper treats the complete fixed mean-scale upper rate in dimension three; it neither determines the untruncated pressure at its critical argument nor extends the particular profile theorem to higher-dimensional positive strata.

**Two-sided LDP corollary.** Combining (51) with [the full lower vertex-shock rate](random-polytope-wall-surface-mean-full-lower.md) gives a good large-deviation principle for \(X_n/M\) at speed \(M\), in both models. Its rate equals the lower-side formula on \(0\le x\le m\), the rate in (51) on \(x\ge m\), and \(+\infty\) on \(x<0\). The two formulas join convexly at their common minimum 0; the assigned value at \(x=0\) is the continuous right-hand limit \(v_0\). The already established mean-scale concentration makes the rate positive off \(m\); convexity then makes each side strictly monotone away from \(m\). Therefore an interval lower bound away from \(m\) follows by subtracting an inner and an outer strict-tail probability with strictly different exponents (using an arbitrarily small threshold slack for any weak endpoint). Intervals containing \(m\) have probability tending to one. Closed-set upper bounds follow from the corresponding strict tails with arbitrarily small slack on either side of \(m\), including at zero by right continuity. The wall-mass tail gives exponential tightness. This is a fixed-scale LDP, not a simultaneous limit in which the deviation itself grows with \(n\).
