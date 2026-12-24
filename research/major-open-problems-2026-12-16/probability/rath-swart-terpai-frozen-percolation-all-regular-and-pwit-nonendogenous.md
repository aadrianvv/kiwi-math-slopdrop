# Frozen percolation is nonendogenous on every regular tree of degree at least three, and on the PWIT

**Answer to Question 9.** [Ráth–Swart–Terpai (2019 preprint, Annals of Probability 2021), §1.7, Question 9, printed p. 2286](https://staff.utia.cas.cz/swart/papers/AOP1507_published_paper.pdf#page=15) ask whether Aldous frozen percolation on general regular trees or the Poisson weighted infinite tree (PWIT) is endogenous, meaning determined by its activation times. They prove nonendogeny for the binary oriented and 3-regular unoriented case and explicitly conjecture the negative answer in both other settings. We prove that answer for every degree at least 3 and for the PWIT. On the PWIT we also construct the branch-independent infinite-volume frozen process, the existence part of their Problem 1. No assertion is made about Problem 1's finite-graph local weak convergence. For the near-critical interval our argument gives a nontrivial bivariate fixed point with a quantified universal limiting profile, without asserting that this particular witness is the canonical conditional independent pair. The two-copy restart theorem in the other companion is distinct.

### 1. Two recursive models and their near-critical coordinates

On the oriented \(d\)-ary tree, \(d\ge2\), use Aldous's recursion
\[
 X=\Phi_U\big(\min_{1\le i\le d}X_i\big),\qquad
 \Phi_t(x)=\begin{cases}x,&x>t,\\ \infty,&x\le t,\end{cases}
\]
with a uniform \([0,1]\) mark \(U\), independent children, and distinguished marginal \(\nu\) having survival
\(W(t)=1\wedge(dt)^{-1/(d-1)}\) for \(0<t\le1\), the residual mass being at infinity. This is [Aldous (2000), §5.4](https://escholarship.org/uc/item/1hf796dx), with the binary version in [RST (1.3)–(1.5), (1.16)](https://arxiv.org/html/1910.09213#S1.SS2). In the finite range let \(u=1-W(t)\), so \(t=t(u)=1/[d(1-u)^{d-1}]\). The marginal in \(u\) is Lebesgue measure plus the remaining mass at infinity. After truncation at a finite cutoff \(a\) in \(u\), replacing all higher values by infinity, the recursion agrees with truncating its output: no removed value could produce a finite result below the cutoff. The one-coordinate marginal is indeed fixed, since the finite output density in \(u\) is \(t(u)d(1-u)^{d-1}=1\).

On the rooted PWIT, the weights \((\tau_i)_{i\ge1}\) to the children of each vertex are a rate-one Poisson process on \((0,\infty)\), independently at different vertices. Use the vertex-side threshold
\[
 Y=\inf_i\Phi_{\tau_i}(Y_i)
\]
with independent child states and marginal \(W(t)=1\wedge t^{-1}\), \(t>0\). The Poisson marking theorem gives output survival
\[
 \exp\left[-\int_{(0,t]} y\,(-dW(y))\right]=1\wedge t^{-1},
\]
so the marginal is fixed. Here \(t(u)=1/(1-u)\); truncation to \([0,a]\cup\{\infty\}\) again commutes with the recursion, which then uses only marks \(\tau_i\le t(a)\), finitely many almost surely. The interpretation of the resulting infinite process is proved in §5 below.

In either model, for \(0\le u,v\le a\), denote the candidate union probability by
\[
 F(u,v)=\mathbb P(Z\le u \ {\rm or}\ Z'\le v).
\]
Here \(Z,Z'\) are the marginal-probability coordinates, with infinity retained, and \(G=1-F\) is the joint upper survival. We shall construct a symmetric continuous \(F\) with \(F(0,v)=v\), and with the finite-finite law absolutely continuous on the square, including no diagonal atom. For \(0<u<v\), the necessary interior identity for a fixed point is
\[
        B(u,F) F_u=a_0(u),                                          \tag{1}
\]
for a function \(a_0\) independent of \(v\), where the two coefficients are
\[
 B(u,F)=
 \begin{cases}
 1-\big((1-F)/(1-u)\big)^{d-1}, & d\text{-ary tree},\\
 (1-F)^{-1}-(1-u)^{-1}, & \text{PWIT}.
 \end{cases}                                                       \tag{2}
\]
The sufficiency of (1) with a smooth diagonal join is checked in §3. For both coefficients write \(B(u,F)=(F-u)b(u,F)\), where \(b\) is smooth and strictly positive near \((0,0)\), and let \(b_0=b(0,0)\) (\(d-1\) and 1, respectively). In the triangle \(0\le u<F\) near the origin, \(B_F>0\), \(B_u<0\), and \(B_u/B\), with \(B_u\) the partial derivative at fixed \(F\), is increasing in \(F\). For the first coefficient, write \(r=(1-F)/(1-u)\); then \(B_u/B=-(d-1)r^{d-1}/[(1-u)(1-r^{d-1})]\). For the second, \(B_u=-(1-u)^{-2}\) and \(B_F=(1-F)^{-2}\), making the same assertions immediate.

### 2. A monotone Volterra continuation from the binary scaling law

For \(v>0\), solve (1) from \(F(0,v)=v\), setting \(a_0(u)=b_0u h(u)\) with \(h\) to be chosen positive. For differentiation in \(v\), the initial-value variational equation gives
\[
 F_v(u,v)=\exp\left[-\int_0^u
           \frac{a_0(w)B_F(w,F(w,v))}{B(w,F(w,v))^2}\,dw\right].     \tag{3}
\]
We want \(F_u(v,v)=F_v(v,v)\), so impose \(h=\mathcal K[h]\) where
\[
 \mathcal K[h] (v)=\frac{B(0,v)}{b_0v}
  \exp\left[\int_0^v\frac{B_u(u,F(u,v))}{B(u,F(u,v))}\,du\right].     \tag{4}
\]
Indeed along the ODE path, the logarithmic derivative of \(B\) is \((B_u+B_F F_u)/B\). Thus (4) equals \(B(v,F(v,v))F_v(v,v)/(b_0v)\), which is the claimed matching condition. The cancellation in (4) is important: for pointwise ordered \(h\)'s their initial-value solutions are ordered by scalar ODE comparison, and then the right side is ordered by the increasing \(B_u/B\). This is a monotone map, not an assumed implicit-function continuation of a singular equation.

Here are strict lower and upper barriers. For a constant \(h>0\), set \(u=vz\) and \(f_{h,v}(z)=F(vz,v)/v\). Its equation is
\[
 f_{h,v}'(z)=\frac{h z}{f_{h,v}(z)-z}\,
             \frac{b_0}{b(vz,v f_{h,v}(z))},\qquad f_{h,v}(0)=1.
\]
At \(v=0\) the solution \(f_h\) has strictly positive \(f_h(z)-z\) on the compact interval \([0,1]\): before \(1\), \(f_h(z)\ge1>z\), and \(f_h(1)>1\) since it increases already on any interior interval. The solution extends boundedly to 1 (after any fixed positive energy gain the denominator is bounded below for the rest of the interval). Ordinary continuous dependence on a compact tube around this solution gives \(f_{h,v}\to f_h\) uniformly as \(v\downarrow0\). In (4) the limit is
\[
 K(h)=\exp\left[-\int_0^1\frac{dz}{f_h(z)-z}\right]
     =f_h(1)(f_h(1)-1)-h.                                          \tag{5}
\]
For the last equality use the homogeneous solution \(F(u,v)=v f_h(u/v)\) for \(B=F-u\). Its derivative at \(u=v\) with respect to the second argument is \(f_h(1)-f_h'(1)\), and (4) is \((f_h(1)-1)(f_h(1)-f_h'(1))\), while \(f_h'(1)=h/(f_h(1)-1)\).

In RST notation \(f_h=2 f_c\) with \(c=h/4\). By [RST §2.4, Lemmas 26, 28 and 29](https://arxiv.org/html/1910.09213#S2.SS4), the positive solution \(c_2\) of \(f_c(1)^2-\tfrac12 f_c(1)=2c\) has a strict sign crossing from positive to negative in that expression minus \(2c\). To see the sign, their decreasing \(R\) satisfies \(R(f_c(1))=1\), while at the positive quadratic root \(g=(1+\sqrt{1+32c})/4\), \(R(g)^2\) equals their function \(h(c)\) in (2.33). Lemma 29 and its proof show \(h(c)>1\) below \(c_2\) and \(h(c)<1\) above it. Hence \(f_c(1)>g\) below and \(f_c(1)<g\) above. By (5), \(K(h)-h\) therefore crosses strictly from positive to negative at \(h_*=4c_2>0\).

Choose constants \(0<h_-<h_*<h_+\) and then \(a>0\) sufficiently small that they are strict barriers of \(\mathcal K\) for all \(0<v\le a\). For each \(h\) between them the initial-value solution exists and is between the constant-barrier solutions by scalar comparison. Uniformly for \(0\le u\le v\le a\), these solutions stay bounded by \(C v\) and at distance at least \(c v\) above \(u\), by the previously checked constant-solution convergence. Measurable \(h\) suffice for the ODE, via the usual integral equation with a bounded measurable time coefficient and locally Lipschitz state dependence; the bounds keep it in that region for the whole interval. Iterate (4) starting with \(h_-\). The iterates increase and stay bounded by \(h_+\). At any fixed \(v>0\), dominated convergence of the coefficients \(h_n\to h\) and Gronwall in that tube give uniform convergence of the corresponding solutions on \([0,v]\); dominated convergence in (4) gives \(h=\mathcal K[h]\). On \(v>0\), the integral in (4) is continuous in \(v\) by continuous initial-value dependence and the same bounds on compact subintervals bounded away from zero. Thus \(h\) is continuous there and (3) and the diagonal junction hold in the classical one-sided sense. Near zero, if \(h_{\inf},h_{\sup}\) are the liminf and limsup of this solution, comparison with constant \(h_{\inf}-\epsilon,h_{\sup}+\epsilon\) in (4) and then (5) gives \(h_{\inf}\ge K(h_{\inf})\) and \(h_{\sup}\le K(h_{\sup})\). The strict signs force both to equal \(h_*\). Rescaling the ODE again yields
\[
       F(vz,v)/v\longrightarrow f_{h_*}(z)
            \quad\text{uniformly for }0\le z\le1.                  \tag{6}
\]
This universal shape is claimed for the constructed local fixed point. In particular \(F(v,v)>v\) for every \(v>0\) in the small window, with a linear gap.

### 3. Genuine fixed coupling, not just a formal PDE

Reflect \(F\) across the diagonal. From (3), \(0<F_v\le1\) on the lower triangle. For fixed \(u>0\), \(F(u,v)\) increases with \(v\); hence \(0\le F_u(u,v)=a_0(u)/B(u,F(u,v))\le F_u(u,u)=F_v(u,u)\le1\). Also
\[
             F_{uv}=-a_0(u) B_F F_v/B^2\le0\qquad(0<u<v).
\]
The reflected function has matching first derivatives on the open diagonal by (4). It follows that \(H(u,v)=u+v-F(u,v)\) has nonnegative rectangular increments: integrate the nonnegative mixed derivative on each side, with no diagonal interface term because the first derivatives match. This argument first applies to rectangles bounded away from the zero axes, and then by continuity to all rectangles. Since \(H(0,v)=H(u,0)=0\), it defines a positive measure on the finite square, with marginals dominated by Lebesgue: \(H(u,a)\) and \(H(a,v)\) have derivatives in \([0,1]\). Append the two missing marginal measures on the one-infinity sides, and add the remaining \(1-F(a,a)\ge 1-2a>0\) at \((\infty,\infty)\). This yields a probability coupling \(\mu_a\) with exactly the truncated marginals and the desired \(F\). Neither the axes nor the finite diagonal carry mass. It is not diagonal by (6) (or directly by positivity of \(a_0\)).

For \(d\)-ary branching, the joint survival of the two minima of the child values is \(G^d\), where the pairs of child values are independent. If the two minima have coordinates \(u,v\) in the finite square, the shared gate retains both with probability \(\min(t(u),t(v))\). Thus the output finite-finite joint density on \(u<v\) is \(t(u)(G^d)_{uv}\). Differentiating (1) in \(v\) with the first choice of (2) gives
\[
                  -F_{uv}=t(u)(G^d)_{uv}.
\]
There are no other finite-finite mass terms: \(G^d\) has the same matching derivatives across the diagonal, and no atom at either edge of a one-coordinate finite interval; the atomless truncated marginals also exclude mass on the axes. Thus the finite-finite measure of the output is \(H\), and the unchanged marginals determine the remaining pieces.

For the PWIT, child pairs of law \(\mu_a\) mark the parent Poisson process independently. Before taking minima, the intensity of retained marks with a finite coordinate at most \(u\) is \(\int_0^u t(x)dx=-\log(1-u)\). The intensity retained in **both** coordinates under thresholds \(u,v\) is the integral of \(\min(t(x),t(y))\) against the child-pair law over \([0,u]\times[0,v]\). The output joint survival is the exponential of minus the union intensity. The proposed \(\log G-\log(1-u)-\log(1-v)\) has zero boundary values on the axes and mixed derivative \(t(u)(-F_{uv})\) on \(u<v\), by differentiating (1) with \(B=1/G-t(u)\). It is continuously matched across the diagonal, hence equals the both-retained intensity by integration. This is exactly the required output joint survival. In both models \(\mu_a\) is now a genuine fixed point of the truncated recursion under shared activation data.

Construct an entire pair of recursive tree processes by using this fixed coupling at depth boundaries and independent shared marks at interior vertices, then taking the consistent limiting finite-dimensional laws (Kolmogorov extension). Each coordinate has the specified truncated recursive-tree-process law jointly with the full marks. This argument works for the PWIT countable labels as well, or only for the finitely many branches used at each vertex after the cutoff. If the threshold indicator at a particular \(t(u)\), \(0<u<a\), were a measurable function of all activation marks, the two copies would give the same indicator, contrary to \(F(u,u)>u\). Thus every threshold in this nonempty window is itself nonendogenous, not only the untruncated value. In particular the canonical conditional independent copies, with conditional success probability \(p_\omega\) of that indicator, have positive one-sided disagreement \(\mathbb E[p_\omega(1-p_\omega)]\). The fixed witness in (6) gives an order-\(u\) lower bound for that canonical disagreement as \(u\downarrow0\): conditionally any coupling's one-sided disagreement is at most \(\min(p_\omega,1-p_\omega)\le2p_\omega(1-p_\omega)\), and the witness one-sided disagreement equals \(F(u,u)-u\). No canonical exact coefficient or uniqueness is required.

### 4. The unoriented regular tree

For the \((d+1)\)-regular tree use the canonical Aldous construction, i.e. for any finite cut subtree take independent outward recursive processes on the complementary branches, with the same marginal in §1. Fill the messages pointing toward the cut using the same recursion. Consistency when moving the finite cut is just the independent-child fixed-point identity; this is the construction of [Aldous §5.4](https://escholarship.org/uc/item/1hf796dx) and of [RST §3.7 in degree three](https://arxiv.org/html/1910.09213#S3.SS7). For completeness the directed state is precisely its first infinite open ray time in this construction. If it is finite, follow children attaining the finite minimum recursively, giving an infinite open ray. Given that its state exceeds a fixed \(t\), the oriented root edge is open at \(t\) only if its mark is at most \(t\) and all children have states exceeding \(t\); when this occurs the child branches are independent with that high-state conditioning. Its probability is \(t W(t)^{d-1}\le1/d\). Consequently the resulting open tree has either 0 or \(d\) children, with mean at most one, so cannot survive. A countable rational-time intersection and the finite-ray construction identify the exact directed threshold.

A fixed unoriented edge with mark \(U_e\) is frozen exactly when one of the \(2d\) outward branch states off its two endpoints is at most \(U_e\). This follows from the finite-cluster orientation argument recalled in §5, or directly from the canonical frozen construction. These \(2d\) sides are independent and independent of \(U_e\); conditional on the entire marked environment two independent versions have independent outward branch pairs jointly with their marks. For any \(t\) in the above window, their one-branch canonical survival is \(W(t)\) and canonical joint survival \(G_{\rm can}(t,t)<W(t)\). Thus the probability that the first frozen status differs from the second in one specified direction conditional on \(U_e=t\) is
\[
              W(t)^{2d}-G_{\rm can}(t,t)^{2d}>0 .
\]
Integrating over the window proves that the frozen status of even a fixed edge is not measurable from the activation marks. This answers the unoriented regular-tree part of Question 9 (as usual the line of degree two is not a supercritical frozen model).

### 5. Infinite-volume existence and what freezes on the PWIT

Construct the one-coordinate recursive tree process with the full marginal \(W(t)=1\wedge1/t\) from §1, by the same consistent-depth construction using independent child states and iid Poisson mark lists. A child edge is forward frozen when its weight \(\tau_i\ge Y_i\). For each vertex \(Y\) is the actual first time of an infinite open forward ray. On \(Y\le t\), its finite minimizing eligible child exists because only finitely many marks are at most \(t\); choose that child and follow the same value recursively. This gives an infinite ray of open edges with marks at most the carried value. On \(Y>t\), there were no children of marked type \(\{\tau<Y_i\le t\}\). By Poisson splitting, conditionally, the open children at time \(t\) are the independent disjoint type \(\{\tau\le t,\ Y_i>t\}\), with number \({\rm Pois}(tW(t))\) and independent child processes conditioned to have \(Y_i>t\). This yields a critical or subcritical Galton–Watson process, hence no infinite ray. For all vertices use rational \(t\), monotonicity and the actual ray at the carried value to get the identification simultaneously in \(t\).

For a general edge, also compute the threshold in the backward side. The threshold on the root side of a root-child edge is the same minimum as in §1 with just that child excluded. Going down the tree, take the minimum over the other children and the already computed parent-side value filtered by the parent edge activation. This inductively defines all side thresholds, with no new randomness. A backward ray first follows finitely many ancestor steps and then heads forward; the same recursion therefore gives the exact oriented threshold. Label an edge frozen if its weight is at least either side's threshold. There is almost surely no equality of a finite edge weight with either threshold excluding that edge. For the child side the attached subtree is independent of the weight; for the parent side use the Poisson insertion formula, since with a designated offspring edge omitted the remaining marked process and the ancestral side do not use its weight. Countably many vertex lists can be handled simultaneously. Distinct edge weights also hold almost surely.

Here is the finite-cluster orientation argument, which uses no degree bound other than local finiteness of the edges active at any finite time. Unoriented open edges are exactly the edges open in both orientations. If some finite unoriented cluster at time \(t\) has an oriented open exit, take the exit of smallest weight \(w\). Its reverse direction froze: at its weight \(w\), there is an oriented open ray from the initial side not using that exit. This ray leaves the finite unoriented cluster via another oriented exit of weight at most \(w\), hence strictly less than \(w\), a contradiction. So finite unoriented clusters equal the respective oriented reachable sets. Before an edge's activation \(w\), the clusters on its two sides are therefore both finite at every \(t<w\) precisely if the side thresholds are above \(w\) (ties have been excluded). This proves the literal infinite-cluster stopping rule, not just existence of a formal message law.

Finally, take two copies conditionally independent given the entire PWIT mark environment. In the marked Poisson insertion formula at its root, insert one edge of weight \(t\) in the nonempty near-critical window with a fresh independent subtree. In that subtree the two child-side thresholds have positive chance of \(Y\le t<Y'\), by §3. Independently, the second copy's other-side threshold (using the original Poisson children only) exceeds \(t\) with probability \(W(t)=1/t>0\). On this event the inserted edge is frozen in the first copy and not in the second. The insertion formula gives a strictly positive expected count of such root-edge differences over the finite window, and hence positive probability that the two configurations differ. This establishes PWIT nonendogeny of the actual frozen edges, not merely of auxiliary thresholds.