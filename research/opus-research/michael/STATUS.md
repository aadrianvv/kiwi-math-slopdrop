# Status: Michael's nowhere-zero selection problem (Question 3.2 / Problem 395)

*AI-generated research draft, not peer reviewed.*

Working state (first save).

**Counterexample to the finite-deficiency clause (being checked).** X = closed unit ball of l_1 with the
pointwise (weak*) topology, which is a compact metrizable space (a Hilbert cube). Y = l_2. For y in X put Cy = (j*y_j)_j.
If ||y||_1 = 1 and Cy is in l_2, let phi(y) = {v in l_2 : <v,Cy> = 0}; otherwise phi(y) = l_2.
* l.s.c.: if y_n -> y with ||y_n||_1 = 1, either ||Cy_n||_2 -> infinity and Cy_n/||Cy_n|| -> 0 weakly, or (subsequence)
  ||Cy_n|| -> R < infinity, then tails are uniformly small, ||y||_1 = 1, Cy in l_2 and Cy_n/||Cy_n|| -> Cy/R weakly.
* no nowhere-zero selection f: by compactness P_N f has no zero for large N; on the N-dimensional l_1 ball it is a
  nonvanishing map to R^N which on the boundary is orthogonal to Cy, so has degree +-1 there. Contradiction.
Deficiency is 0 or 1; replace Y by R + l_2 and phi by {0}+phi to get deficiency 1 or 2.

**Deficiency exactly one:** true for separable Y (earlier note, to be rechecked); nonseparable Y being studied.
