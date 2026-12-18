# A metric coalescent that comes down from infinity after a positive delay

This gives a negative answer to [Daniel Lanoue, *The Metric Coalescent*, arXiv:1406.1131 (2014), §10.1 Open Problem 1, printed p. 57](https://arxiv.org/pdf/1406.1131#page=57). The question asks whether, for every initial probability measure, the support is either almost surely infinite at all times or almost surely finite at every strictly positive time. The counterexample is on the Euclidean line, with a smooth strictly positive rate satisfying Lanoue’s H1–H2. Unlike his §9.2 example of positive probability of still having infinite support at a specified time, here the process actually changes from infinite to finite at a strictly positive threshold with positive probability. The rate is nonmonotone; the argument does not address the additional class of decreasing power-law rates. Focused searches for the original question and finite-support dichotomy found no exact prior counterexample.

**Theorem.** For every \(T>0\) there exist a smooth function \(\phi:(0,\infty)\to(0,\infty)\), with \(\phi(r)\to\infty\) as \(r\downarrow0\), and a countably supported initial probability measure on \(\mathbb R\) for which:
* almost surely the coalescent has infinite support for all \(0\le t\le T\);
* with a probability strictly between zero and one, the support is finite at every \(t>T\);
* on the complementary event, the support remains infinite for every \(t\).

The initial measure can have all exponential moments.

## 1. Rates and the ordered-token realization

Put \(x_0=0\) and \(x_i=4^i\) for \(i\ge1\). Give every \(x_i\) positive initial mass; one may take mass \(1/2\) at \(x_0\) and masses proportional to \(e^{-x_i^2}\) at \(i\ge1\), summing to \(1/2\). Let \(\rho\) be a nonnegative smooth bump supported in \((-1/4,1/4)\), at most one, with \(\rho(0)=1\). Set
\[
 \phi(r)=\frac{1}{T}\left[
       \frac{e^{-r}}r
       +\sum_{i\ge1}\left(\log(i+1)-\frac{e^{-4^i}}{4^i}\right)\rho(r-4^i)
       \right].
\]
The bump supports are disjoint and locally finite, and their coefficients are positive. This is smooth and satisfies H1 and H2 in Lanoue’s discussion following the main theorem ([printed p. 4](https://arxiv.org/pdf/1406.1131#page=4)). The hub-to-leaf rate is \(\phi(x_i)=\log(i+1)/T\). Every positive leaf difference \(4^j-4^i\), \(j>i\ge1\), is an integer not equal to any \(4^k\): it is \(4^i(4^{j-i}-1)\) with the second factor odd and at least three. Thus it meets no bump support, and
\[
 \sum_{1\le i<j}\phi(x_j-x_i)
 \le \frac1T \sum_{j\ge2}(j-1)
           \frac{\exp(-3\cdot4^{j-1})}{3\cdot4^{j-1}}<\infty. \tag{1}
\]

Use Lanoue’s ordered infinite-token construction (his §2 and the discrete-support discussion of §9.2). Sample the initial token locations independently from the initial measure. Each site starts as the owner of all tokens sampled there, represented by the smallest label among them. Upon the first clock between two representatives, if both are still solvent the lower label wins the entire holding; killed owners never return. Labels of representatives are finite and distinct almost surely, and conditional on the sampled locations the first clocks for distinct site pairs are independent exponentials with the required rates. Only these first clocks matter, because if both owners remain solvent at a later time they were solvent at all earlier times.

The support of the measure is exactly the set of solvent owner sites. In this discrete example each solvent site retains all its original tokens and so has mass at least its initial mass by the strong law; a site that loses has no tokens. These assertions hold simultaneously in time: they hold first at every rational time in the token realization; for each owner the possible death clocks to smaller representatives are finitely many, and right continuity of the measure then gives the same statement at every time. To see the last implication directly, each site mass can be tested by a continuous function supported in a neighborhood of that site containing no other possible site. The whole initial set is closed, so no off-site mass or finite accumulation point enters the support.

## 2. A genuine delayed entrance

Write \(D\in(0,\infty]\) for the death time of \(x_0\), with \(D=\infty\) if the hub never loses. The hub has only finitely many smaller labels, hence \(D\), when finite, must be one of finitely many continuous first-clock times conditionally on the initial sample. In particular \(\Pr(D=T)=0\). Let \(E_i\) be the first clock between the hub and \(x_i\). The \(E_i\) are independent with
\[
 \Pr(E_i>t)=(i+1)^{-t/T}. \tag{2}
\]
The same follows conditional on the entire sampled sequence, since the rates are deterministic. For each finite time horizon, only finitely many leaf–leaf clocks ring before that horizon, almost surely by (1) and a union bound on their expected number. This assertion holds jointly for every finite horizon by using integer horizons.

By (2) and independent Borel–Cantelli, \(\{i:E_i>T\}\) is infinite almost surely. For each rational \(r>T\), \(\{i:E_i>r\}\) is finite almost surely, by summability. All these properties hold on a single probability-one event; no conditioning on \(D\) is being used.

At time \(T\), all leaves with \(E_i>T\) other than the finitely many touched by leaf–leaf clocks before \(T\) are still alive. By monotonicity the support is infinite for all \(t\le T\). If \(D>T\), then for every \(t>T\) choose a rational \(r\in(T,\min\{D,t\})\). At time \(r\) any leaf whose label exceeds the hub’s and which has never been touched by a leaf–leaf clock before \(r\) is alive precisely if \(E_i>r\): the hub stays alive throughout this interval and always wins against that leaf. The other leaves number finitely many, since only finitely many site representatives precede the hub and only finitely many leaf–leaf clocks rang. The support at \(r\), hence at \(t\), is finite. Conversely, if the hub dies by \(T\), none of the infinitely many leaves with \(E_i>T\) can lose to the hub. At every finite horizon all but finitely many of them also have no leaf–leaf clock, so the support is infinite forever.

The event \(D>T\) has positive probability because if the first token starts at the hub, the hub is immortal. The complementary event also has positive probability: when the first token starts at \(x_1\) and the second at \(x_0\), the hub’s only lower-label competitor is the immortal \(x_1\), and the first clock between them is less than \(T\) with positive probability. This proves the theorem and refutes both alternatives of the proposed dichotomy.
