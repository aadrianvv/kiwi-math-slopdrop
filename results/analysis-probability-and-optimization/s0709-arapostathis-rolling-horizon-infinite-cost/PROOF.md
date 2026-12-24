# Exponentially convergent relative values with infinite-cost rolling horizons

Research draft, 18 December 2026; independently checked within the project, not externally refereed. [Arapostathis (2019), printed p. 293, questions (A)–(B)](https://pubsonline.informs.org/doi/pdf/10.1287/stsy.2019.0040#page=2) asks which structural hypotheses make the finite rolling-horizon selectors stabilizing and asymptotically optimal for average cost. We separate this from pointwise RVI convergence, even exponential convergence on each finite set, even when the optimal kernel resets independently at every step, and even when **every stationary policy is uniformly geometrically ergodic in total variation**. The latter example has a positive recurrent rolling-horizon chain with infinite cost, not a claim that a Doeblin chain can be transient. Two variants make the rolling-horizon chain null recurrent or transient. We do not give general sufficient conditions.

## 1. Model and statements

The countable state space is \(\mathbb N_0\), and there are two actions at every \(i\). Let
\[
 \nu(j)=\frac{63}{64}\,64^{-j},\qquad V(i)=8^i,\qquad
 \beta=\nu(V)=\frac98.
\]
Reset \(R\) costs \(V(i)\) and has next-state law \(\nu\). Advance \(A\) costs \(a(i)=2\cdot4^i\) and has next-state law \(q_i\delta_{i+1}+(1-q_i)\nu\), where \(1/2\le q_i<1\). All kernels are irreducible and aperiodic, including under every stationary randomized decision rule, since every row has a strictly positive refresh to the fully supported \(\nu\). Finite actions satisfy the continuity requirements for the discrete action topology, and \(\min\{V(i),a(i)\}\to\infty\) is the original inf-compact running-cost hypothesis. All finite-horizon expected costs are finite from each state since finitely many advances increase \(i\) by at most that horizon and the refresh law has finite exponential moments at bases 4 and 8.

Let \(U_H\) be the \(H\)-step minimum cost with zero terminal charge. A horizon-\(H\) rolling policy repeatedly uses a first-step minimizing action for \(U_H\) at the current state, with the same finite \(H\). The unique Bellman minimizer for the infinite-horizon bias \(V\) is reset; the optimal expected average cost is \(\beta\). For every finite set of states the relative values \(U_H(i)-U_H(0)\) converge exponentially fast to \(V(i)-V(0)\). For every fixed \(H\ge1\), nevertheless, every minimizing selector for the finite horizon, iterated as a rolling policy, has infinite expected average cost from **every** initial state. With \(q_i=1/2\), all stationary controls have uniform geometric total-variation mixing and the rolling policies have infinite invariant cost as well. The choices \(q_i=(i+1)/(i+2)\) and \(q_i=1-2^{-i-2}\) give respectively null recurrent and transient rolling policies.

## 2. Bellman equation and exact value-iteration control

The excess of advance over reset in the Bellman equation with bias \(V\) is
\[
 \Delta_i=a(i)+q_i V(i+1)-V(i)-q_i\beta>0,
 \tag{1}
\]
since \(q_iV(i+1)\ge4V(i)\). The reset Bellman cost is \(V(i)+\beta\). To identify the average optimum rigorously without an unjustified telescoping boundary term at infinity, set \(e_H(i)=V(i)+H\beta-U_H(i)\) and \(b_H=\nu(e_H)\). Dynamic programming gives
\[
 e_{H+1}(i)=\max\{b_H,\ q_i e_H(i+1)+(1-q_i)b_H-\Delta_i\},\qquad e_0=V .
 \tag{2}
\]
In particular \(b_{H+1}\ge b_H\). All these expectations are finite, for example \(U_H\ge0\) and \(U_H\le V+(H-1)\beta\) for \(H\ge1\) by resetting.

Write \(g_H(i)=[e_H(i)-b_H]_+\). From (2) and monotonicity of \(b_H\),
\(g_{H+1}(i)\le[q_i g_H(i+1)-\Delta_i]_+\).
Writing \(Q_{i,j}=\prod_{r=0}^{j-1}q_{i+r}\) including \(Q_{i,0}=1\), positivity of the \(\Delta_i\)'s lets us iterate and telescope the \(V\)-terms:
\[
 g_H(i)
  \le \left[Q_{i,H}V(i+H)-\sum_{j=0}^{H-1}Q_{i,j}\Delta_{i+j}\right]_+
  =\left[V(i)-\sum_{j=0}^{H-1}Q_{i,j}
                   \bigl(a(i+j)-q_{i+j}\beta\bigr)\right]_+.
 \tag{3}
\]
In particular \(g_H(i)\le V(i)\). Since \(q_i\ge1/2\) and \(a(i)-q_i\beta\ge4^i/2\),
\[
 g_H(i)\le4^i\,\bigl[\,2^i-\tfrac12(2^H-1)\,\bigr]_+.
 \tag{4}
\]
It is zero for \(i\le H-2\). Equation (2) then yields
\[
 0\le b_{H+1}-b_H
 \le \sum_i\nu(i)q_i g_H(i+1)
 \le \sum_{i\ge H-2}\nu(i)V(i+1)
 =O(8^{-H}).
\]
Thus there is a finite \(b_\infty\) with \(b_\infty-b_H=O(8^{-H})\). On \(i\le H-2\), equation (2) and \(g_H(i)=0\) give \(b_{H-1}\le e_H(i)\le b_H\). This proves the stated exponential convergence on each fixed finite set. It also gives \(U_H(i)/H\to\beta\) from each \(i\); since every policy's \(H\)-step expectation is at least \(U_H(i)\), its lower Cesàro limit is at least \(\beta\). Always resetting achieves \(\beta\) and is the unique minimizing action of the displayed Bellman solution by (1). The standard RVI subtraction at each step only adds state-independent constants to \(U_H\), and changes neither its relative values nor its selectors.

## 3. Every finite rolling horizon fails

For fixed \(H\), the cost of always advancing for \(H\) steps is at most \(C_H4^i\), since
\(\mathbb E[4^{X_{t+1}}\mid X_t]\le 4\cdot4^{X_t}+\nu(4^j)\) under advance. Starting with reset costs at least \(8^i\) before any future nonnegative costs. Thus for all sufficiently large \(i\) depending only on \(H\), the unique first finite-horizon action is advance. This does not contradict the compact convergence in §2: by (2)–(4), each fixed \(i\) eventually has reset as its unique first action as \(H\) grows. The incorrect action simply recedes with the horizon.

Fix \(H\) and a state \(j\) in its advance tail. From any initial state \(i\) the probability \(p_{i,j}\) of moving to \(j\) on the next step is strictly positive, under either action or any mixture. Conditional on taking that first step, the next \(t-1\) transitions can all be direct advances, with probability at least \(2^{-(t-1)}\); then the stage-\(t\) cost is \(2\cdot4^{j+t-1}\). Thus the expected stage-\(t\) cost is at least \(2p_{i,j}4^j2^{t-1}\) for \(t\ge1\). This proves infinite expected average cost from every initial state, not just a divergence under some invariant initial distribution.

When \(q_i=1/2\), each stationary policy's kernel has the same minorization \(\frac12\nu\); the standard common-refresh coupling gives uniform geometric total-variation convergence and a unique invariant probability \(\pi\). It has full support and, in the advance tail, \(\pi(j+t)\ge 2^{-t}\pi(j)\), so its invariant cost is infinite too.

For \(q_i=(i+1)/(i+2)\), a refresh (the independent \(\nu\)-component, or a reset action) always occurs eventually: a no-refresh trajectory advances monotonically and its probability from \(j\) for at least \(t\) steps is at most
\(\prod_{r=0}^{t-1}q_{j+r}=(j+1)/(j+t+1)\).
Successive fresh \(\nu\) choices imply visits to 0 infinitely often. In the advance tail the same product is exact and has divergent sum, so the mean time until the next refresh there is infinite. From 0 there is positive probability to jump immediately to that tail, ruling out finite mean return to 0. Thus the rolling chain is null recurrent. For \(q_i=1-2^{-i-2}\), the product of the tail \(q_i\)'s is positive, giving a monotone escape from any sufficiently large \(j\) with positive probability; irreducibility therefore gives transience. In all three variants the optimal reset policy remains iid.

## 4. The same example gives a terminal-penalty boundary

Any fixed nonnegative terminal cost \(\Psi(i)=o(V(i))\) leaves **all** finite rolling horizons with the same bad advance tail. For a fixed horizon \(H\), always advancing has expected terminal cost at most \(\Psi(i+H)+C_H'\): either there has been no refresh (end state \(i+H\)), or bound the contribution by summing over each possible last refresh time and its law \(\nu\), without requiring independence of the event it was last. Those finitely many expectations are finite because \(\Psi=o(8^i)\). Thus the total is \(o(V(i))\) as \(i\to\infty\), still beating a first reset at sufficiently large \(i\). In contrast a terminal cost \(\delta V\) for any fixed \(0<\delta\le1\) reaches the exact relative bias after finitely many iterations. Indeed repeat (2)–(3) with \(e_0=(1-\delta)V\), changing the right side of (3) by subtracting \(\delta Q_{i,H}V(i+H)\) inside the positive part. Since \(Q_{i,H}V(i+H)\ge4^H V(i)\), every \(g_H(i)=0\) as soon as \(\delta4^H\ge1\). Full support of \(\nu\) then gives \(e_H\equiv b_H\), hence exact bias up to a constant. This is a comparison inside this model, not a general prescription requiring the unknown true bias.

## 5. Scope and priority

[Arapostathis–Borkar, arXiv:1902.01048, §6, Theorems 6.2 and 6.4](https://arxiv.org/pdf/1902.01048#page=25) obtain rolling-horizon stabilization and, with additional hypotheses, asymptotic optimality under a cost-compatible bound of the form \(\min_a c(i,a)\ge\theta V(i)-C\). Their assumptions fail here since \(\min_a c(i,a)/V(i)\to0\); the positive optimal-kernel drift by itself is particularly strong here (\(P_RV=\beta\)). Earlier rolling-horizon error-bound and convergence results under uniform stability hypotheses do not assert this conclusion from bare total-variation Doeblin mixing with an unbounded, noncompatible cost; see the references collected in the original question. The new obstruction distinguishes geometric mixing of a policy's state from finite average running cost, and convergence of bias at every individual state from the uniform control at large states needed for rolling horizons. It does not assert instability under the published cost-compatible hypotheses.
