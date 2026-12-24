# Quenched densities and exponential moments for regular-tree and PWIT freezing times

This sharpens [the all-regular-tree and PWIT conditional-support theorem](rath-swart-terpai-all-regular-and-pwit-conditional-support.md). For the branch-independent frozen processes there, the finite conditional law at every vertex is absolutely continuous, has a density positive almost everywhere on the whole allowed interval above the uncensored threshold, and has **locally exponentially integrable density**. More precisely, for each compact supercritical interval \(J\) there is a deterministic \(\lambda_J>0\) such that
\[
          \mathbb E\int_J e^{\lambda_J g_\omega(t)}\,dt<\infty .
\]
This covers the oriented \(d\)-ary tree for every \(d\ge2\) and the PWIT; it does not claim general exact density moments or a canonical bivariate formula. The exact second-norm value in the [binary theorem](rath-swart-terpai-binary-frozen-percolation-conditional-density-support.md) is a separate calculation specific to the known binary seed. The proof here uses the actual canonical replicas only through the all-time positive disagreement proved for the support theorem, not by identifying the near-critical fixed-point witness as canonical.

### 1. Uniform small-interval replica estimates

Let \(\xi_\omega\) be the conditional root law given all marks, \(\nu\) its annealed marginal, \(W(t)=\nu((t,\infty])\), and \(G_p(t)=\mathbb E[\xi_\omega((t,\infty])^p]\). The joint law of \(p\) conditional iid replicas obeys the corresponding \(p\)-copy recursion with shared marks and independent child \(p\)-tuples, by conditional subtree independence. For \(p\ge2\), \(G_p(t)\le G_2(t)=W(t)-\delta(t)\), where the continuous disagreement function \(\delta(t)\) is strictly positive in the supercritical finite range. In the regular model \(d t W(t)^{d-1}=1\); on the PWIT \(tW(t)=1\).

Write \(D_p(I)=\mathbb E[\xi_\omega(I)^p]\) for \(I=(a,b]\subset J\), and \(|I|=b-a\). In a root outcome counted by \(D_p(I)\), assign each replica to the child attaining its finite minimum. Finite ties between distinct children have probability zero, since marginals are continuous and different child tuples independent, and there are only countably many pairs to test.

If the same child is responsible in all \(p\) replicas, for the regular tree that child's tuple must lie in \(I^p\), the gate must be at most \(b\), and every other child must have all its coordinates above \(a\). This gives an upper probability \(d b G_p(a)^{d-1}D_p(I)\). On the PWIT the responsible child's weight must be at most \(b\), its tuple must lie in \(I^p\), and no original other retained edge can give any coordinate at most \(a\). The one-fold marked Poisson insertion bound gives \(b G_p(a)D_p(I)\): the other retained process has the usual \(p\)-copy root survival \(G_p(a)\) by the recursion. On every fixed compact supercritical \(J\), the strict gap and continuity make either coefficient at most \(\rho_J<1\), for all \(p\ge2\) and uniformly over sufficiently short \(I\subset J\).

If \(m\ge2\) different children are responsible, partition the \(p\) labeled replicas into their \(m\) nonempty groups, of sizes \(k_1,\ldots,k_m\). Count ordered groups and ordered distinct children, and divide by \(m!\): each actual assignment is counted in exactly its \(m!\) group orderings, including when some sizes coincide. For a fixed ordered size list there are \(p!/\prod k_j!\) group placements. Drop all extra competition conditions. In the regular case bound the number of ordered distinct children by \(d^m\). On the PWIT, the \(m\)-fold marked Poisson insertion formula, restricting each responsible edge weight to \([0,b]\), contributes at most \(b^m\) in place of \(d^m\). In both cases each group's coordinate event on its independent marked child contributes \(D_{k_j}(I)\). Thus with \(e_p=D_p(I)/(p!\,|I|^p)\), \(C_J\ge\max(d,\sup J)\) when relevant, and \(C_0\) a bound on the marginal density over \(J\),
\[
 e_1\le C_0,\qquad
 e_p\le\frac{1}{1-\rho_J}\sum_{m=2}^p\frac{C_J^m}{m!}
       \sum_{\substack{k_1+\cdots+k_m=p\\k_j\ge1}}
                  \prod_{j=1}^m e_{k_j}\quad(p\ge2).                \tag{1}
\]
Every index in the inner sum is smaller than \(p\). The analytic function \(E(z)\) near zero with \(E(0)=0\) defined by
\[
 E=C_0 z +(1-\rho_J)^{-1}(e^{C_J E}-1-C_J E)
\]
exists by the ordinary analytic implicit-function theorem (the derivative of the last term in \(E\) at zero vanishes). Its Taylor coefficients are nonnegative by the same recurrence, and dominate the \(e_p\)'s term by term. For fixed small \(\lambda_J>0\) this proves the uniform bound
\[
         \mathbb E e^{\lambda_J \xi_\omega(I)/|I|}
                   \le 1+E(\lambda_J)<\infty .                    \tag{2}
\]

### 2. Density and its precise positivity set

Approximate \(\xi_\omega|_J\) by its equal-length dyadic-bin densities. Equation (2) bounds their expected squared \(L^2(J)\) norms uniformly (a bounded initial number of coarse partitions cause no problem). The norms increase under nested refinement, so they are bounded almost surely. The \(L^2\)-bounded dyadic martingale on \(J\), for a fixed such environment, therefore has an \(L^2\) and almost-everywhere limit, whose integrals on each dyadic cell are the given conditional masses. This is \(g_\omega|_J\), and Fatou's lemma in (2) yields the stated exponential integrability. Gluing over countably many compact supercritical intervals gives a jointly measurable finite density. The critical endpoint and, on the finite-degree tree, the upper endpoint have no atom since the marginal has none; the ordinary threshold is strictly supercritical almost surely. On every finite-degree branch the resulting density is globally in \(L^p\) for all finite \(p\), since for each environment it vanishes below a random strictly supercritical threshold and there is a compact interval up to the upper endpoint containing the residual support.

For almost every deterministic finite supercritical \(t\), the finite density satisfies the usual minimum-of-independent-variables formula, with a term from each child contributing its own density times all the competing child survivals. The regular-tree gate multiplies by \(\mathbf1_{\{\tau<t\}}\). On the PWIT the density of each child after its own gate has factor \(\mathbf1_{\{\tau_j<t\}}\); there are finitely many contenders on each bounded time window. Every competing survival is strictly positive by the positive-tail theorem, also after a gate. These identities hold at all nodes simultaneously for almost every deterministic \(t\) by Fubini, and \(\mathbb E g_\omega(t)=\nu'(t)>0\) for such \(t\). Hence for fixed generic \(t\) the event \(B_i=\{g_i(t)>0\}\) obeys the Boolean recursion of uncensored percolation:
\[
 B_i=\{\tau_i<t\}\cap \bigcup_{j=1}^{d}B_{ij}
 \quad\text{(regular)},\qquad
 B_i=\bigcup_{j:\tau_{ij}<t} B_{ij}
 \quad\text{(PWIT)}.
\]
At a fixed \(t\) these events imply an infinite strictly \(t\)-open ray by following a successful child. Their probabilities are positive and solve \(b=t[1-(1-b)^d]\) or \(b=1-e^{-tb}\) by independent branches and Poisson thinning. The unique positive solution is the corresponding bare survival probability. Thus the events agree almost surely with the bare ray event for almost every deterministic \(t\). A further Fubini application gives for almost every environment \(g_\omega(t)>0\) at Lebesgue-a.e. \(t\) above the uncensored threshold, with zero density below. The support theorem supplies the residual infinity atom on finite-degree branches, and no infinity atom on PWIT branches.

### 3. Integrability uniformly into the PWIT tail

In fact on the PWIT there are deterministic \(T_0,\lambda>0\) for which
\[
           \mathbb E\int_{T_0}^\infty
                      (e^{\lambda g_\omega(t)}-1)\,dt<\infty .       \tag{3}
\]
To see this, fix an early \(s\) with \(\delta(s)>0\). Since the PWIT marginal is finite a.s., some \(T_0\) gives positive canonical-pair probability of \(A\le s<B\le T_0\). In the marked Poisson root list, consider the set of child edges of this type and with weight in \((A,B)\). Its intensity \(\ell=\mathbb E[(B-A)\mathbf1_{\{A\le s<B\le T_0\}}]\) is strictly positive. For every \(t\ge T_0\), require one such edge and no other edge retained with value \(\le t\) in either replica. The first requirement's set is a subset of the full retained union, and Poisson splitting gives probability exactly \(\ell G_2(t)\). This creates one specified directional disagreement, hence \(\delta(t)\ge\ell G_2(t)\) and \(tG_2(t)\le (1+\ell)^{-1}\).

For interval \((a,b]\) with \(a\ge T_0\vee1\) and \(b\le(1+\epsilon)a\), take \(0<\epsilon<\ell\). The same-child multiplier is uniformly bounded by \((1+\epsilon)/(1+\ell)<1\). Redo (1) with \(e_p=a^2 D_p(I)/(p!|I|^p)\). The marginal density is \(t^{-2}\), so \(e_1\le1\), and the \(m\)-child coefficient now has \(b^m a^{2-2m}\le(1+\epsilon)^m\) for \(m\ge2\). The same analytic majorant yields \(\mathbb E[e^{\lambda \xi_\omega(I)/|I|}-1]\le C/a^2\) with constants independent of the location. Use this estimate on fine dyadic cells of every sufficiently large unit interval, pass by Fatou as in §2, and sum the inverse-square bounds, proving (3). In particular PWIT conditional densities are in \(L^p\) almost surely for every finite \(p\) globally too: the critical threshold leaves a positive random gap at the left, while (3) deals with infinity. No precise global expected norm at the critical edge is claimed.
