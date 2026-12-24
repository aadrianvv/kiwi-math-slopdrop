# The coprime-grid adversarial profile with a bounded translate horizon

Keep the notation and primitive-point convention of the main Chalk–Moser–Erdős profile. In [Erdős 1958 p. 5](https://doi.org/10.4153/CMB-1958-002-9) the other translate is unconstrained above; we address the new restriction that all its coordinates remain close to the first coordinate.

**Theorem.** Let x be uniform on the integers in \([X,2X]\). Fix an integer horizon \(Y=Y(X)\to\infty\), and put
\[
 W=\min(Y,X),\qquad L=\log\log W.
\]
For fixed \(d\ge2\) take integer sides \(h_1,\ldots,h_d\to\infty\) bounded by \(L^A\) for some fixed \(A\), and put \(H=\max h_j\), \(K=\prod_{j=2}^d h_j\). The first-coordinate interval is \([x,x+h_1-1]\); allow all free translates \(x\le y_j\le x+Y\). If \(K/L\to\kappa\in[0,\infty]\), the set of attainable primitive fractions converges in probability in Hausdorff distance to
\[
 \left[\mathbb E\left(V_d-1/\kappa\right)_+,\ \frac1{\zeta(d)}\right],
 \qquad
 V_d=\prod_p(1-p^{-(d-1)})^{B_p},\quad
 B_p\ \text{independent},\quad \mathbb P(B_p=1)=1/p.
 \tag{1}
\]
The lower endpoint is zero at \(\kappa=0\) and \(1/\zeta(d)\) at \(\kappa=\infty\). At \(\kappa=0\) the minimum is **exactly zero** with high probability.

In particular the least common side ensuring a primitive point for every translate within distance Y is asymptotic in probability to \((\log\log\min(Y,X))^{1/(d-1)}\). For the individual horizons \(Y(x)=\lfloor\exp((\log x)^\alpha)\rfloor\), fixed \(0<\alpha\le1\), this is the natural-density normal order \((\alpha\log\log x)^{1/(d-1)}\). A fixed positive power of \(\log x\) in the horizon instead gives \((\log\log\log x)^{1/(d-1)}\). Thus the finite-horizon scale is not determined by the unconstrained normal order. Focused priority searches found related shift-uniform bounds and random visibility laws as credited in the main note, but no exact profile at a restricted horizon. The problem with arbitrary y remains the original named problem; this is a companion, not a second interpretation of it.

## 1. Two cutoffs and a realizable modulus

Set
\[
 Z=\exp((\log W)/L^{A+4}),\qquad U=\min(Y+H,3X).
\]
Eventually \(H<Z<U\). Uniformly over all \(h_1\) rows \(a=x+i\), with probability tending to one,
\[
             L_i^-:=\omega_{H<p\le Z}(a)=(1+o(1))L,\qquad
             L_i^+:=\omega_{H<p\le U}(a)=(1+o(1))L.       \tag{2}
\]
This is the same moment estimate as in the main proof, with a cutoff of arbitrary growing size. Specifically choose an integer \(s>A+2\) and at either cutoff also truncate at \(X^{1/(4s)}\). The mean sum of \(1/p\) is \(L+O(\log L)+O_s(1)\) by Mertens, because \(\log\log Z=L-(A+4)\log L\), \(\log\log U=L+o(1)\), and the auxiliary truncation has \(\log\log X-O_s(1)\ge L-O_s(1)\). There are only \(O_s(1)\) prime divisors past the auxiliary truncation in any \(a\le3X\). The \(2s\)-th centered moment of the truncated count is \(O_s(L^s)\): compare to independent Bernoulli divisibilities, with \(O_s(1/X)\) error on each at most \(2s\)-prime tuple from synchronized counts of a single residue class, and at most \(X^{1/2}\) tuples. Markov's inequality and the \(h_1\le L^A\) union bound prove (2).

Take \(M_x\) to be the product of all primes at most H together with those \(H<p\le Z\) dividing at least one row. On the event (2),
\[
 \log M_x\le H\log H+\log Z\sum_i L_i^-
                =o(\log W)\le o(\log Y).
 \tag{3}
\]
Indeed the second term is at most \(2(\log W)/L^3\) for all sufficiently large X on the event. Thus each residue class modulo \(M_x\) has at least \(\lfloor Y/M_x\rfloor\) representatives in \([x,x+Y]\), tending to infinity. In particular **every** choice of independent residues at the prime factors can occur inside the required horizon, by applying ordinary CRT separately in each coordinate. No assumption on the size of any particular CRT representative is needed.

## 2. Width-uniform control of primes that the modulus does not specify

If \(p\) divides all coordinates and \(p>Y+H\), each coordinate differs from \(a\) in absolute value by less than \(Y+H\); thus it literally equals \(a\). There is at most one such cell per row, no matter how many primes divide it. If instead \(U=3X\), no prime \(>U\) divides any row. In all cases the loss from \(p>U\) is therefore at most \(h_1\) cells, a fraction \(1/K=o(1)\).

Every prime in \((Z,U]\) has a unique row if it occurs at all, and never covers more than one cell in that row. In particular for estimates uniform over all translates, its row budget is \(L_i^+-L_i^-=o(L)\) by (2). For *attainability*, where \(K\ll L\) makes \(o(L)\) insufficient, use the following sharper observation. After any arbitrary fixed CRT assignment modulo \(M_x\), take each \(y_j\) uniformly in its assigned progression intersected with the horizon (independently is allowed). For any \(Z<p\le U\) we have \(p\nmid M_x\). For a fixed cell in its row the probability that \(p\) divides just the second coordinate is at most
\[
                      1/p+2M_x/Y.
\]
This follows by counting a residue in a consecutive progression of length at least \(\lfloor Y/M_x\rfloor\) with step coprime to p. A common divisor must in particular divide that coordinate. Summing this bound over the at most \(K\) cells of each row and at most \(2L\) such primes per row on (2), the expected fraction lost to \((Z,U]\) is at most
\[
                        2L(1/Z+2M_x/Y)=o(1).
 \tag{4}
\]
This bound is uniform over all controlled residue assignments, including those depending on x. Thus any primitive fraction computed using only the controlled primes is within \(o(1)+1/K\) of a genuine attainable fraction, by choosing at least one progression tuple with no greater loss than the expectation. This handles the upper endpoint and intermediates even when \(K/L\to0\).

## 3. Match the full limiting interval

For a fixed small-prime assignment \(\rho\) (all p up to H), write \(R_i(\rho)\) for its survivors in row i. Among primes \(H<p\le Z\), each row's \(L_i^-\) primes are private to that row, and each can be used to delete any one specified cell via its coordinate residues. It can instead be disabled by making one free interval miss its residue. Thus the exact range of survivor counts **before** uncontrolled primes is
\[
                  \left[\sum_i(R_i(\rho)-L_i^-)_+,\quad \sum_iR_i(\rho)\right]
                         \cap\mathbb Z.                    \tag{5}
\]
All the residue choices giving these integers fit inside the horizon by (3), and actual fractions approximate all of (5) by (4). Conversely every actual count is no greater than \(\sum_iR_i(\rho)\) and at least \(\sum_i(R_i(\rho)-L_i^+)_+-h_1\), by the row budget and the unique diagonal cell. These upper and lower estimates use the actual small-prime residues of that translate.

For clarity the small-prime estimates of the main theorem remain uniform here. Fix a prime cutoff z and \(Q_z=\prod_{p\le z}p\). Row fractions surviving up to z equal \(V_{d,z}(a)\) within \(O_d(Q_z/\min_{j\ge2}h_j)\), and their row averages against any fixed bounded test have period-average error \(O(Q_z/h_1)\). The expected fraction of possible deletions by \(z<p\le H\) is \(O_d(\sum_{p>z}p^{-2}+\log\log(3H)/K+H/X)\), uniformly over the assignments, by the row divisibility probability \(1/p+O(1/X)\) and expansion of the other-coordinate bounds \(1/p+1/h_j\). If \(\kappa>0\) the last two terms tend to zero. Period averaging and then \(z\to\infty\) give the endpoints in (1), with either \(L_i^-\) or \(L_i^+\) because their uniform error divided by K tends to zero. Integer mesh \(1/(h_1K)\to0\) then gives the interval by (5).

If \(\kappa=0\), every row has \(L_i^-\ge K\) with high probability, so (5) attains zero and uncontrolled primes cannot restore a deleted point. To obtain the upper endpoint, select the small-prime assignment to disable every prime \(h_*<p\le H\) in a free coordinate of minimum width \(h_*=\min_{j\ge2}h_j\). For remaining medium primes \(z<p\le h_*\), each free-coordinate factor is at most \(2/p\); the expected lost fraction is \(O_d(\sum_{p>z}p^{-d})+o(1)\), with no assumption \(K\gg L\). Thus this one assignment has upper endpoint in (5) tending to \(1/\zeta(d)\) in probability, and all its intermediates are approximated in actual translates by (4). For an arbitrary assignment the count cannot exceed the small-z-prime survivor count, which gives the same limiting upper bound by periodic averaging. This proves (1) also at \(\kappa=0\).

Finally at common side \((1-\varepsilon)L^{1/(d-1)}\) use \(L_i^-\ge K\) in (5) for exact emptiness, and at side \((1+\varepsilon)L^{1/(d-1)}\) the lower endpoint in (1) is strictly positive, since \(\operatorname{ess\,sup}V_d=1\): omit all primes up to a fixed cutoff and control the independent small tail. Rounding the sides has no effect on the limit. For the displayed individual horizons, bracket \(Y(x)\) on \([X,2X]\) by \(Y(X)\) and \(Y(2X)\); the least guaranteed side is monotone in the horizon and both bracket scales are asymptotic. Summation of the dyadic exceptional fractions gives the stated natural-density conclusions.
