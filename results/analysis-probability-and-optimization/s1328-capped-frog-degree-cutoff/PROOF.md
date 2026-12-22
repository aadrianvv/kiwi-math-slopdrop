# Exact degree cutoff for the one-entry nonbacktracking frog comparison

Use the self-similar comparison of [Hoffman–Johnson–Junge (2017), §2.2](https://arxiv.org/pdf/1404.6238#page=5) with one sleeper at each nonroot vertex and degrees \(d\) at the root and \(d+1\) elsewhere. Frogs take unbiased nonbacktracking paths, stop at the root, and a descendant subtree admits its first entrant only, retaining a fixed, nonanticipating choice at simultaneous entries. In this **comparison model**, the root is recurrent for \(d=2\) by HJJ, and for **every \(d\ge3\)** the mean total number of returns is at most one. For \(d=3,4,5\) it is at most \(107/108,561/640,14899/18750\), respectively. Thus the literal binary capped comparison cannot prove ternary recurrence. This does not imply weak recurrence or transience for the original ternary simple-walk model; the latter is recurrent by [mt0-svg, 2026 preprint, theorems in the introduction and “linear growth”](https://github.com/mt0-svg/frog-model-tree/blob/main/paper/main.tex#L737-L742), using uncapped planted responses. The distinction matters for [HJ&J Open Question 3](https://arxiv.org/pdf/1404.6238#page=3).

[Rosenberg (2018), pp.812–813](https://alea.math.cnrs.fr/articles/v15/15-30.pdf#page=2) discusses the difficulty of extending the binary self-similar approach to the ternary tree and proves recurrence of the different alternating-degree comparison. [Poly Mathews Jr., Theorem 2](https://arxiv.org/pdf/2309.14443#page=4) compares self-similar versions at **fixed original drift** while varying degree; unbiased drift changes with degree, so that comparison is not the bound here. The generating-function order is standard in this literature (cf. [Johnson–Junge](https://arxiv.org/abs/1602.04411)); we prove the needed instance directly. Part of the qualitative high-degree transience follows trivially by domination from transience of the original model and is not new; the decisive scope here is ternary, with one elementary degree-uniform expectation bound.

## The closure and its PGF order

A cavity receives an entrant from its parent at time zero and counts exports to that parent. One uniformly selected child opens because of the entrant. The dormant frog at the cavity vertex chooses the parent, this first child, or one of the other children with respective probabilities \(1/(d+1),1/(d+1),(d-1)/(d+1)\). These cases, respectively, create one extra export, make no change, or open a second child. Each child entrance triggers its own fresh cavity; assign independent response counts and internal paths, unused until entrance. This is valid since the retained entrant's forward continuation is fresh and future entries into the same descendant cavity are suppressed. At the top vertex every export from child \(i\) chooses independently between the parent and the \(d-1\) other children, with probability \(1/d\) each. A directed choice to a child opens it if not yet opened. Equivalently explore the reachable set in the directed graph of all those choices from the one or two initially open children, and count the reachable arrows to the parent. Arbitrarily delayed arrows from a reached child are eventually read; chronological order does not change this closure.

Let \(F_d\) denote the resulting PGF operator on the independent child responses. This operator is increasing in the pointwise order of each child PGF on \([0,1]\). For fixed \(x\), mark each parent arrow bad independently with probability \(1-x\); the PGF is the probability of no reachable bad arrow. Fix all other child arrows and their marks and withhold the arrows of child \(i\). If \(i\) is not reachable, its choices cannot change the event. If \(i\) is reachable and the presently reachable vertices contain a bad arrow, success is impossible. Otherwise each of \(i\)'s arrows must individually avoid a bad parent arrow or a destination from which a bad arrow is reachable using the fixed arrows. This condition is sufficient: a path that uses \(i\) again can be shortened by taking its final departure from \(i\). Conditional on this fixed data and on its response count \(m\), all \(m\) choices are independent and acceptable with the same probability \(s\in[0,1]\). The conditional success probability is \(s^m\). The extra parent arrow from the sleeper is marked independently too or included in the fixed data. Averaging proves the asserted monotonicity.

## The unit-response supersolution

Give every child exactly one export (PGF \(g(x)=x\)). From \(i=1,2\) initially open children let \(P_i(d)\) denote the expected number of parent arrows produced by the closure. A child's reachability is determined without its own arrow, and its own arrow points to the parent with probability \(1/d\). Consequently \(P_i(d)\) is the expected number of reached children divided by \(d\). If \(a\) children have been reached and \(p\) arrows are pending, the terminal mean reached count \(M(a,p)\) obeys
\[
  M(a,p)=\frac{d-a}{d}M(a+1,p)+\frac{a}{d}M(a,p-1),\qquad
  M(a,0)=a,\quad M(d,p)=d.
\]
There are \(d-a\) unused destinations; in that branch the newly reached child replaces the processed pending arrow. In particular \(P_i=M(i,i)/d\). The full cavity mean under the unit response is \(U_d=[1+2P_1(d)+(d-1)P_2(d)]/(d+1)\). The recursion gives the small cases:
\[
\begin{array}{c|ccc}
 d&P_1(d)&P_2(d)&U_d\\ \hline
 3&17/27&23/27&107/108\\
 4&71/128&97/128&561/640\\
 5&1569/3125&2159/3125&14899/18750 .
\end{array}
\]
For \(d\ge6\), the union of the reachable sets from two sources gives \(P_2\le2P_1\). One active child has a single chain of choices until repetition or a parent arrow, so
\[
 P_1(d)=d^{-1}\sum_{j=0}^{d-1}\frac{(d-1)\cdots(d-j)}{d^j}
       =\int_0^\infty e^{-u}[e^{-u}(1+u)]^{d-1}\,du
       \le P_1(6)=899/1944<1/2,
\]
with empty product one. Thus \(U_d\le[1+2dP_1(d)]/(d+1)<1\) for all these \(d\) as well.

For any nonnegative integer \(Y\) with mean at most one, \(x^Y\ge1-(1-x)Y\) for \(0\le x\le1\). Applying this to the unit response output shows \(F_d g\ge g\) for \(g(x)=x\). In the depth-truncated model start beyond the last sleeper with response \(g_0=1\) (no returns), and recurse \(g_{m+1}=F_d g_m\). Since \(g_0\ge g\), coordinatewise monotonicity gives \(g_m\ge F_dg\ge g\) for every \(m\ge1\). Taking the derivative from the left at one bounds the mean by \(U_d\). For any fixed synchronous time \(t\), a depth cutoff at least \(t\) does not affect the model up to \(t\); the truncated bound thus bounds expected exports by time \(t\) in the infinite cavity without requiring that changing the cutoff preserve the identity of the first entrant under a common stack coupling. Monotone convergence in time gives \({\bf E}V_\infty\le U_d\). The root has one initial frog, which opens just one such cavity and does not itself return in the nonbacktracking model, completing the proof.
