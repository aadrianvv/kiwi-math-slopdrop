# An explicit conditional sampler for binary frozen percolation

[Ráth–Swart–Terpai (2021), Question 5, printed p. 2285](https://staff.utia.cas.cz/swart/papers/AOP1507_published_paper.pdf#page=14) asks for an explicit characterization of the extra randomness needed beyond the activation marks. This gives a **constructive** answer for their distinguished oriented binary recursive tree process: root quantile randomness and explicit independent node-by-node choices generate exactly the full conditional configuration. The analytic input is the [conditional density and positive infinity atom](rath-swart-terpai-binary-frozen-percolation-conditional-density-support.md). This is not a classification of all alternative representations, all frozen solutions, or any minimal/canonical extra-randomness factor. The formulas use limits of finite-mark calculations; no finite-time exact algorithm is asserted.

Let the observed marks be \(\omega=(\tau_i)_i\), let \(F_i(t)=\Pr(X_i\le t\mid\omega)\) for \(0\le t\le1\), let \(r_i(t)=1-F_i(t)\) (including the atom at infinity), and set \(p_i=r_i(1)>0\). The finite density \(g_i\) is the derivative \(F_i'\) almost everywhere. All laws conditional on \(\omega\) use the ordinary order with infinity above finite times.

### 1. Compute the conditional CDF and density from the marks alone

For a fixed vertex \(i\), start at generation \(n\) of its subtree with the deterministic leaf CDF \(F^{(0)}(t)=1-(1\wedge(2t)^{-1})\), with the value at zero understood as zero. Recursively compute the next CDF at each parent of mark \(u\) by the following rule, using the two current child CDFs \(F_1,F_2\):
\[
 F_{\rm parent}(t)=
 \begin{cases}
 0,&t\le u,\\
 (1-F_1(u))(1-F_2(u))-(1-F_1(t))(1-F_2(t)),&t>u .
 \end{cases}                                                       \tag{1}
\]
Indeed the minimum of independent children lies in \((u,t]\) exactly when the output is at most \(t\). The recursive-tree-process leaf axiom therefore makes the root result \(F_i^{(n)}(t)\) precisely the conditional CDF given the first \(n\) generations of subtree marks. For each rational \(t\), and at \(t=1\), it converges almost surely to \(F_i(t)\) by martingale convergence. Since \(F_i\) is continuous on the whole finite interval by the companion density theorem, monotonicity in \(t\) upgrades this to uniform convergence (choose a finite mesh controlling the increments of the limit CDF, then sandwich between mesh points). This holds simultaneously at all countably many vertices.

The derivatives of the finite CDFs in (1) may also be used: on each compact interval \([a,1]\), \(a>1/2\), they converge almost surely in \(L^2\) to \(g_i\). To see this, integrate the density against a deterministic test to obtain
\[
  (F_i^{(n)})'=\mathbb E[g_i\mid \hbox{the first }n
      \hbox{ generations of subtree marks}]
\]
as an \(L^2([a,1])\)-valued identity, by Fubini and the conditional laws; it is integrable in squared norm by (1) of the density theorem. The Hilbert-valued conditional expectations converge in \(L^2\) and a.s. in the Hilbert norm: convergence in mean square follows by projecting on the increasing mark fields, and Doob's inequality applied to the norm of the tail differences gives almost-sure convergence along a summable subsequence and then for the full sequence. Alternatively use the uniform CDF limit in (1) and choose a jointly measurable derivative version by limits of positive-length rational difference quotients where the derivative exists. Every evaluation at a finite sampled state below is insensitive to the null choice of version.

### 2. Exact top-down randomization

First draw \(X_\varnothing\) from \(F_\varnothing\) with the atom \(p_\varnothing\) at infinity, using an independent uniform and the usual quantile. At each vertex \(i\) with drawn state \(x\), independently use new uniforms for the conditional child-pair draw below. Use (1) to obtain the numerical conditional distributions in the rule.

* **Finite state \(x=t\).** With respective weights
  \[
       g_{i1}(t)\,r_{i2}(t),\qquad g_{i2}(t)\,r_{i1}(t),
  \]
  choose which child carries \(t\), and set that child's state exactly equal to \(t\). Draw the other child's state from its conditional law restricted to \((t,\infty]\), then normalized. The weights have positive sum for almost every sampled finite \(t\), and the restrictions are nonzero since each includes its infinity atom. Such a finite state always has \(t>\tau_i\).
* **State \(x=\infty\).** Set \(u=\tau_i\). Choose among the three disjoint types with weights
  \[
       p_{i1}p_{i2},\qquad F_{i1}(u),\qquad r_{i1}(u)F_{i2}(u).
  \]
  For the first type put both children at infinity. For the second draw child 1 from its \(\le u\) restriction and child 2 from its full conditional law. For the third draw child 1 from its \(>u\) restriction and child 2 from its \(\le u\) restriction. In the last two types the draws are independent given the type. The weights sum to \(p_i\); zero-weight types are omitted.

The formula for the finite state is the actual disintegration of the independent child law: almost surely there are no finite ties, and the density that child \(j\) realizes the minimum at \(t>\tau_i\) is its finite density at \(t\) times the other child's survival at \(t\). On that branch, the unseen child above \(t\) retains precisely its truncated distribution. The formula at infinity partitions the event of a failed gate or two infinite inputs into disjoint product events, so it too is the actual disintegration. All quantiles, weights and choices are measurable. Assign any rule on null finite-state exceptions.

To verify the *full* claim, conditional on the entire mark field the two child subtree configurations are initially independent, with their own conditional laws. The parent's state is only a function of their two root states and its observed mark. Conditional on the two child root states, the child subtree fields consequently factor, with the respective child conditioned laws. This identity follows by testing products of bounded functions of the two subtree fields against tests of their root states and using the product conditional law. Thus the displayed formulas first give the correct conditional law of the child pair given its parent, and factorization gives the remaining independent subtree distributions at every subsequent split. Induction proves equality for every finite cylinder of the configuration. Since the tree is countable this proves equality of the complete conditional law. One root uniform and at most three independent uniforms per node suffice for the displayed implementation.

In this representation every sampled finite time is transmitted along a unique infinite ray. At each finite-state step exactly one child inherits the state. Distinct incomparable vertices have independent finite atomless marginals before conditioning on the marks, so a countable union excludes any equal finite value at incomparable vertices; a value cannot recur off its carrying ray. The known RST existence of a constant-value ray is therefore accompanied here by the explicit conditional distribution of the next carrying child and of its sibling. Finally the full conditional field is nonatomic almost surely, even though its root has an infinity atom: a configuration with a finite coordinate has zero probability by the finite densities at every node, and the all-infinite configuration has probability zero since the states at each depth are iid before conditioning and each is infinite with probability \(1/2\). This last unconditional zero-probability event still has zero conditional probability almost surely.

**Scope and prior.** The general conditional-law fixed point and conditional independent copies are standard RTP constructions; see [Mach–Sturm–Swart, *A new characterization of endogeny*, §4](https://arxiv.org/abs/1801.05253) and RST (1.10)–(1.11). Here the contribution is the explicit finite-mark posterior recursion and the model-specific, locally factored top-down draw, including both the finite-state carrier rule and all infinity cases. Targeted searches on the exact Question 5 and conditional sampling did not identify this frozen-model construction as prior.
