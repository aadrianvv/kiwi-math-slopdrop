# A small common-law witness for failed finite-tree domination

Work at terminal height \(H\) in the [fractional transport theorem](pemantle-peres-finite-tree-domination-fractional-transport.md), pruning both trees at that height. When both pruned trees are nonempty and the transport system is infeasible, a target witnessed by a deterministic finite automaton with at most \(|T|+2\) states and a common i.i.d. alphabet with at most \(|T|\) atoms satisfies
\( \Pr(T'\text{ succeeds})>\Pr(T\text{ succeeds}). \)
The probabilities admit a polynomial-size symbolic encoding by dyadic powers. This does not assert polynomial bit length for the expanded rational fractions.

## The dual and an integer exponent gap

Use the notation of system (1) in the transport theorem. Farkas's lemma supplies nonnegative capacities \(a_x\), for each nonroot \(x\) of \(T\), and signed multipliers \(b_{x,y'}\) for the flow equations, with
\[
 b_{\operatorname{par}(x),y}\le a_x+\sum_{y'\in y^+}b_{x,y'},\qquad
 \sum_{y'\in(\rho')^+}b_{\rho,y'}>\sum_{x\ne\rho}a_x .
\]
In fact add the capacity row with coefficient \(a_x\) to each flow equation in the form \(w_{x,\operatorname{par}(y')}-\sum_{x'\in x^+} w_{x',y'}=0\) with coefficient \(b_{x,y'}\), substituting the fixed unit root mass. The nonroot coefficients must be nonnegative and the root constant must exceed the total capacity. Normalizing the strict gap to at least one gives a rational feasibility problem of polynomial size; a rational solution of polynomial bit length exists by ordinary rational linear programming. Clearing denominators using their product preserves polynomial bit length and gives integers.

For a node \(y\) of either tested tree at the depth of \(x\), put \(F_x(y)=0\) at level \(H\) and define recursively
\[
 F_x(y)=\sum_{y'\in y^+}\min_{x'\in x^+}
                 \bigl(a_{x'}+F_{x'}(y')\bigr).
\]
On \(T'\) induction gives \(F_x(y)\ge\sum_{y'\in y^+}b_{x,y'}\). On \(T\), choosing \(x'=y'\) for the diagonal comparison gives \(F_\rho(\rho)\le\sum_{x\ne\rho}a_x\). Hence \(F_\rho(\rho')-F_\rho(\rho)\ge1\).

## A common alphabet and the exact law

Start the deterministic automaton at \(\rho\) of \(T\). Its states are the vertices of \(T\) and accepting and rejecting sinks. At an internal state \(x\), a fresh uniform label on \([0,1]\) selects either immediate absorption into accept, with weight 1, or a child state \(x'\), with weight \(\varepsilon^{a_{x'}}\). Divide by the total weight and assign contiguous intervals in any fixed order. At terminal depth without acceptance the path rejects. Absorbing accept ignores the remaining labels; by pruning, an early accepted prefix lies on a tested full-height path. Each internal state contributes at most \(\deg^+(x)\) cutpoints, so the common interval refinement has at most \(1+\sum_x\deg^+(x)=|T|\) atoms. Give each atom its length as probability and use this one common i.i.d. law on both trees. The outcome of the selector at one state need not be independent of that at another state for the same label.

If \(q_x(y)\) is failure from state \(x\) before reading any child labels of tested node \(y\), independent subtrees give
\[
 q_x(y)=\prod_{y'\in y^+}
 \frac{\sum_{x'\in x^+}\varepsilon^{a_{x'}}q_{x'}(y')}
      {1+\sum_{x'\in x^+}\varepsilon^{a_{x'}}};\qquad q_x(y)=1\text{ at level }H.
\]
Let \(N=|T|+|T'|\) and \(d_y\) be the number of edges in the tested descendant subtree. Induction bounds \(q_x(y)\) between \((N+1)^{-d_y}\varepsilon^{F_x(y)}\) and \((N+1)^{d_y}\varepsilon^{F_x(y)}\), since a minimum term is present, with at most \(N\) other terms and denominator between 1 and \(N+1\). With \(\varepsilon=2^{-1-2N\lceil\log_2(N+1)\rceil}\), the unit exponent gap implies \(q_\rho(\rho')<q_\rho(\rho)\). The cutpoints and resulting exact probabilities are sums, ratios and differences of a polynomial number of explicitly specified dyadic powers, with binary-encoded exponents. The automaton and the two recurrences are checkable without a list of the accepted words.

For example, take height two, with child degrees \((3,1)\) for \(T\) and \((2,2)\) for \(T'\). Give the two children of \(T\) costs \(2,0\), the three leaves of its first child cost 0, and the sole leaf of its second child cost 1. The root exponents are then \(3\) and \(4\) respectively. If only \(T\) is empty after pruning, an accept-all target witnesses failure without using the LP.
