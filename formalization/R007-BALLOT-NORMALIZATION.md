# R007: A finite ballot lower bound and a self-contained normalization

This complements the [marked size-preserving switch](R007-SIZE-PRESERVING-SWITCH.md) and its [polynomial, two-sided gap margin](R007-DURFEE-GAP-MARGIN.md). The following bound is weaker than classical graphicality estimates, but it is finite, uniform in every orbit below, and avoids bringing those estimates into a native proof of the ratio. This is a mathematical proof, not a claim that the full ranked equivalents have been verified.

## On every fiber, and even on every sign orbit

Fix *any* Durfee coordinates \((d,X,Y)\) of area \(n\). Independently at each \(i\) leave \((X_i,Y_i)\) in place or exchange \(X_i\) and \(Y_i\), with equal probabilities. This keeps the side, the area, and each individual unordered pair unchanged; ties simply have two identical outcomes. Read \(Z_i=Y_i-X_i\) from \(i=d\) down to 1 after the independent swaps. These are centered, integer-valued increments with deterministic absolute values \(a_i=|Y_i-X_i|\). Put \(T=\sum a_i\le n\).

For a walk with these increments, killed on first entering the negative integers, the potential \(h(x)=1+x\) on surviving positions has nondecreasing expectation, with value zero after killing. Indeed, from \(x\ge0\), the unconditional expected value of \(1+x+Z_i\) is \(1+x\), and replacing its values at \(x+Z_i<0\) by zero can only increase it: a negative **integer** is at most \(-1\). On survival the final value is at most \(1+T\). Starting at zero gives
\[
  \Pr(\text{all reverse partial sums are nonnegative})\ge\frac{1}{1+T}.
\]
Every such sign choice passes the conjugate-dominance cuts: the gap \(H_k=\sum_i\min(i,k)Z_i\) is the sum of the first \(k\) suffix sums \(\sum_{i\ge\ell}Z_i\), \(\ell=1,\ldots,k\). Each fixed sign choice is an involutive permutation of the exact size/side fiber. Averaging over a uniform partition therefore gives the genuinely finite bound \(P_n(C)\ge1/(1+n)\), also after conditioning on any nonempty side or sign orbit. No independent-sign assertion is being made after imposing the dominance event.

## Getting polynomial grand-canonical mass using the single-wing local limit

One may use Hardy–Ramanujan directly for the ordinary partition count as in the marked-switch note. Alternatively the following route uses only the full-wing lattice local limit plus elementary estimates, with no external partition-count or graphicality asymptotic. Let \(h=\log 2\). At \(q_d=e^{-h/d}\) conditional on side \(d\), the mean area is
\[
 a_d=d^2+2\sum_{i=1}^{d}\frac{i}{e^{hi/d}-1}.
\]
It is increasing, with \(d^2\le a_d\le(1+2/h)d^2\). Also \(a_{d+1}-a_d=O(d)\): the change in each old summand, for \(t=hi/d\) and \(u=hi/(d+1)\), is bounded by \(2i(t-u)/(tu)=2/h\), since \(e^x-1\ge x\) and \(e^t\le2\). The new summand is \(d+1\).

For each large \(n\) choose the greatest **even** \(d\) with \(a_d\le n\), so \(d\asymp\sqrt n\) and \(n-a_d=O(d)\). The side weights \(q^{j^2}\prod_{i\le j}(1-q^i)^{-2}\) attain their maximum at \(d\): their decreasing consecutive ratios \(q^{2j+1}/(1-q^{j+1})^2\) are \(>1\) at \(d-1\), \(<1\) at \(d\), and \(\le1/9\) for \(j\ge2d\). Thus \(Q_q(D=d)\ge 1/(2d+2)\).

Prescribe the two independent wing areas to be
\(\lfloor(n-d^2)/2\rfloor\) and \(\lceil(n-d^2)/2\rceil\). Both differ by \(O(d)\) from their common true mean \((a_d-d^2)/2\). For each wing the variance is \(\sum_{i\le d}i^2 e^{hi/d}/(e^{hi/d}-1)^2\asymp d^3\), since \(x\le e^x-1\le 2x\) on \([0,h]\). The standardized displacements consequently tend to zero. The full-wing lattice local limit (first weight 1, exactly \(d\) consecutive weights, tilt scale \(d/h\)) gives a probability \(\gg d^{-3/2}\) for **each** prescribed integer, with positive zero-displacement Gaussian density. Hence
\[
 Q_q(A)\gg d^{-4},\qquad Q_q(A\cap C)\gg d^{-6}.
\]
The second inequality uses the finite ballot result under the exact-size uniform law, not sign independence after both individual wing areas are fixed. These polynomial bounds, and the same exponentially small unconditional side and occupancy tails as in the switching argument, recover its \(O(n^{-1/4}\sqrt{\log n})\) deficit and polynomial-margin conclusions. This deliberately does not optimize the lower-bound power.

There is also a sign-orbit variant of the switch: at a late index where \(X_j>Y_j\), swap the two counts rather than moving one particle. The gap rises by \(2(X_j-Y_j)\min(k,j)\ge k\) and the unordered pair remains invariant. Given an orbit with \(m\) unbalanced late indices, each pre-conditioning orientation count is binomial \((m,1/2)\). The finite ballot estimate applies on that very orbit; orbits with few such indices would still have to be controlled before using this variant for a global quantitative estimate.
