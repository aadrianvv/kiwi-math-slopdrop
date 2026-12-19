# The half-line exactly minimizes the return-time tail

Research draft, 19 December 2026. **Exact old target:** the final question in §1.3 of Gurel-Gurevich and Nachmias, [*Nonconcentration of return times*](https://arxiv.org/pdf/1009.1438#page=4), arXiv September 2010 and Ann. Probab. 41 (2013), 848–870, p. 851, asks whether the half-line \(\mathbb N_0\) minimizes the tail of the first return time at a root of degree one, over all connected infinite graphs. The answer is yes at every time. Their Theorem 1.1 already proves the \(1/(d\sqrt t)\) order. Their discussion [immediately after Theorem 1.2](https://www.ma.huji.ac.il/~origurel/papers/GGN10.pdf#page=2) already uses the half-line with \(d-1\) root leaves for order sharpness. What is new here is the exact finite-time optimality and equality classification. No exact answer was located in targeted literature searches for the question, half-line return domination, or the sharp degree-one tail. The adjacent questions about hitting-time and commute-time nonconcentration are not claimed here.

**Theorem.** Let \(G\) be an arbitrary infinite connected locally finite graph, \(o\) of degree \(d\), and \(\tau_o^+=\inf\{j\ge1:X_j=o\}\) for discrete-time simple random walk from \(o\). For every integer \(t\ge3\),
\[
 \Pr_o^G(\tau_o^+\ge t)\ \ge\ {1\over d}\Pr_0^{\mathbb N_0}(\tau_0^+\ge t)
 \ =\ {1\over d}\,2^{-(t-2)}{t-2\choose\lfloor(t-2)/2\rfloor}.
\tag{1}
\]
The sharp infimum is attained by attaching \(d-1\) leaves to the root of \(\mathbb N_0\). At \(t\le2\) the sharp infimum is \(1\) for loopless graphs. For every fixed \(t\ge3\), equality in (1) holds precisely when \(d-1\) neighbor-edges at \(o\) are to leaves, and after deleting those leaves the degree-one rooted graph has an initial stem whose first branching vertex, if any, is at distance \(k\) with \(2k\ge t\). In particular the unique optimizer simultaneously for all \(t\), up to a rooted graph isomorphism, is the line with the specified root leaves. The arguments also cover parallel edges with degrees counted with multiplicity; graphs are taken loopless.

## 1. A pointwise comparison for bounded-increment nonnegative martingales

Let \(u_m(j)=\Pr_j^{\mathbb Z}(\tau_0>m)\) for integers \(j\ge0\), with \(\tau_0\) allowed at time zero. Thus \(u_0(j)=\mathbf 1_{j>0}\), \(u_m(0)=0\), and \(u_{m+1}(j)=(u_m(j-1)+u_m(j+1))/2\) for \(j\ge1\). Extend these sequences oddly to all integers, preserving this recurrence at every integer. Let \(p_m(i)\) be the time-\(m\) kernel of the ordinary symmetric \(\pm1\) walk from zero. The initial adjacent differences of the odd extension are one on edges with left endpoints \(-1,0\), zero elsewhere. Therefore
\[
 u_m(j+1)-u_m(j)=p_m(j)+p_m(j+1),\qquad j\ge0.
\tag{2}
\]
These differences decrease weakly as \(j\) increases: exactly one of the displayed arguments has the correct parity, and \(p_m\) decreases on the nonnegative points of that parity. In particular the linear interpolation \(U_m\) on \([0,\infty)\) is concave. It has a strict kink at any integer \(j\ge1\) with \(m+j\) odd and \(m\ge j-1\), since the slopes there differ by \(p_m(j-1)-p_m(j+1)>0\). Formula (2) also gives the binomial expression for \(u_m(1)\).

Suppose \(Y\ge0\), \(|Y-x|\le1\) and \(\mathbb E Y=x\). If \(x\ge1\), lower-bound \(U_m(Y)\) by the secant on \([x-1,x+1]\). Its expected value is \([U_m(x-1)+U_m(x+1)]/2=U_{m+1}(x)\); the recurrence at the two integers bracketing \(x\) gives the equality by linear interpolation, including integer \(x\). If \(0<x<1\), the secant on \([0,x+1]\) gives \(\mathbb E U_m(Y)\ge x U_m(x+1)/(x+1)\ge x U_m(2)/2=U_{m+1}(x)\), by concavity and \(U_m(0)=0\). At \(x=0\) the claim is trivial. Applying the inequality one step at a time, for a nonnegative martingale \(M\) started at \(x\) with unit-bounded steps, \(U_{m-j}(M_j)\), \(0\le j\le m\), is a submartingale. Thus
\[
 \Pr(M_m>0)\ \ge\ \mathbb E U_0(M_m)\ \ge\ U_m(x).
\tag{3}
\]
A positive-probability strict secant at any step, or a terminal value strictly between 0 and 1 with positive probability, makes the corresponding comparison strict.

## 2. A harmonic unit-current coordinate

Wire the vertices at graph distance \(R\) into one sink in the radius-\(R\) ball. Put potential zero at \(o\) and constant positive potential at the sink, chosen so that the total current into \(o\) is one, with unit edge conductances. The finite radius-\(R\) ball is finite and connected, and since \(G\) is infinite the sink is nonempty. For the voltage \(f_R\), every edge drop is at most \(1\): a level strictly between two unequal endpoint values separates \(o\) from the sink; all currents across the level cut flow in the same direction and their sum is one by conservation. The maximum principle makes the voltage nonnegative, so \(0\le f_R(v)\le d_G(o,v)\) whenever \(R\ge d_G(o,v)\), by summing increments on a shortest path. Take a diagonal limit on the countable vertex set. The result satisfies
\[
 f(o)=0,\quad f\ge0,\quad f\text{ harmonic off }o,\quad
 |f(v)-f(w)|\le1\ (v\sim w),\quad\sum_{v\sim o}f(v)=1.
\tag{4}
\]
Harmonicity and the current identity pass to the limit because all neighbor lists are finite. The construction does not use recurrence.

From \(v\ne o\), use \(M_j=f(X_{j\wedge\tau_o})\), where here \(\tau_o\) is the time to hit \(o\) for the walk from \(v\). This is a nonnegative martingale with unit-bounded increments, and \(\{M_m>0\}\subseteq\{\tau_o>m\}\) whether or not \(f\) vanishes elsewhere. Thus \(\Pr_v(\tau_o>m)\ge U_m(f(v))\). Now all root-neighbor voltages are at most \(1\), so \(U_m(f(v))=f(v)u_m(1)\). Averaging the first step from \(o\), with \(m=t-2\), gives (1). When \(d=1\), this is exactly the original stochastic order. In the proposed extremizer the first step to an added leaf forces return at time 2, whereas the first step to the line gives the half-line law. This proves sharpness.

## 3. Exact equality and finite horizons

First suppose \(d=1\). If the graph is not the half-line, follow its unique degree-two stem up to the first vertex \(v_k\) of degree at least three, with root \(v_0=o\). The stem edges are bridges, and every vertex before \(v_k\) has exactly the line transitions, so return probabilities up to time \(2k-1\) are exactly those of the half-line. This gives equality in (1) for \(t\le2k\). For larger times choose the potential in §2. For every sufficiently large wiring radius, unit current across each stem edge gives \(f_R(v_i)=i\), \(0\le i\le k\). Moreover every other neighbor of \(v_k\) has potential at least \(k\): the attached region has boundary values \(k\) at \(v_k\) and at least \(k\) at any wired shell vertices, so apply the finite maximum principle. These properties pass to \(f\). The outward voltage increments at \(v_k\) sum to \(1\); since there are at least two outward edges and each increment is nonnegative, some outward edge goes to \(w\) with \(f(w)=k+\delta\), \(0\le\delta<1\).

In the dynamic inequality in §1, after the deterministic first step from the root, \(v_k\) can be reached in \(k-1\) steps with positive probability without hitting \(o\). If \(t\ge2k+1\) is odd, the next transition uses \(U_{t-k-2}\), which has a strict kink at \(k\) by (2). The possible transition to \(w\) is strictly inside the secant interval \([k-1,k+1]\), so this transition gives positive strictness. If \(t\ge2k+2\) is even, first take the edge to \(w\). The next transition uses \(U_{t-k-3}\) and this time it has a strict kink at \(k\). Since the transition back to \(v_k\) is strictly inside \([k+\delta-1,k+\delta+1]\), it gives positive strictness. These are allowed dynamic steps because the corresponding interpolation indices are nonnegative. This proves strict inequality for every \(t\ge2k+1\).

For general \(d\), an equality case cannot have a root-neighbor vertex \(v\) with \(f(v)=0\) and any neighbor other than \(o\): bouncing along that edge gives positive probability of survival to every finite horizon. Nor can it have a root-neighbor with \(0<x=f(v)<1\). If \(m=t-2\) is odd, \(U_{m-1}\) kinks strictly at \(1\), so \(U_{m-1}(x+1)/(x+1)>U_{m-1}(2)/2\) in the very first step of (3). If \(m\) is even, harmonicity at \(v\) requires a neighbor other than \(o\), so with positive probability the walk bounces repeatedly along this edge and ends at \(v\) without hitting \(o\). At that terminal value \(U_0(x)=x<1\); hence again there is strictness. By (4), exactly one root incident edge therefore has voltage \(1\) at its other endpoint; all other vertices adjacent to \(o\) have voltage zero and no neighbors other than \(o\). Parallel edges to such a vertex would still force immediate return and count separately as incident edges. With simple graphs these are precisely \(d-1\) distinct leaves. After discarding those immediate-return branches, the remaining tail is \(1/d\) times the degree-one case. Together with its classification this proves the equality statement (for multigraphs, leaves there mean pendant vertices with possibly parallel incident edges).
