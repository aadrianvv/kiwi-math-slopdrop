# Jointly ergodic point processes with no planar perfect matching

Research draft, 18 December 2026. [Holroyd, *Geometric properties of Poisson matchings*, PTRF 150 (2011), pp. 512, 514](https://link.springer.com/content/pdf/10.1007/s00440-010-0282-y.pdf#page=4), Question 5, asks for jointly ergodic planar point processes, both of intensity \(1\), that provably admit no planar translation-invariant matching. Page 512 defines planarity by requiring the two **closed** segments of any two distinct matched pairs to be disjoint. The question does not require independence or general position. Under that exact definition there is a periodic-support example with a Haar random phase that admits no planar perfect matching at all, even without equivariance or stationarity of the matching.

Take the deterministic red set \(R_0=5\mathbb Z^2\) and candidate blue set
\[
 B_{\rm can}=(6\mathbb Z^2\cup 7\mathbb Z^2)\setminus5\mathbb Z^2.
\]
Both sets are periodic with period \(210\mathbb Z^2\). In the half-open period square \([0,210)^2\) the red set has \(42^2=1764\) points. The blue candidate count is
\[
 (35^2+30^2-5^2)-(7^2+6^2-1)=2016 .
\]
Indeed, the intersection of \(6\mathbb Z^2\) and \(7\mathbb Z^2\) is \(42\mathbb Z^2\); the points to remove on \(5\mathbb Z^2\) come from \(30\mathbb Z^2\) and \(35\mathbb Z^2\), intersecting in \(210\mathbb Z^2\). Choose any \(1764\) candidate residues and keep exactly their periodic extensions as \(B_0\).

For **every** red \(r\in210\mathbb Z^2\) and every \(b\in B_0\), the nonzero integral vector \(b-r\) is coordinatewise divisible by \(6\) or by \(7\). Write \(b-r=g u\) with \(u\in\mathbb Z^2\) primitive and \(g=\gcd(|b_1-r_1|,|b_2-r_2|)\ge6\). Then
\[
 r+5u\in5\mathbb Z^2=R_0
\]
is a different red point in the relative interior of the segment \([r,b]\). Any matching that includes \([r,b]\) and covers this other red point has two intersecting closed segments, which is forbidden. A planar perfect matching is therefore impossible, since it would have to cover both red points. This argument does not assume the other red point's partner is local and does not require an invariant rule.

To normalize the intensity, divide both sets by \(5\), so each contains \(1764=42^2\) points per period square of side \(42\). Translate them by the **same** independent uniform phase on \(\mathbb R^2/(42\mathbb Z^2)\). Their joint law is stationary, simple, disjoint, and ergodic under translations: the pair is an equivariant factor of Haar measure on this transitive translation torus. The pointwise obstruction survives every translation, so no randomness in the proposed matching can repair it.

This answers Question 5 for the literal closed-segment and jointly ergodic scope. It relies essentially on collinear screening points, and gives no obstruction for independent Poisson processes or examples in parallel-free position (Questions 1–4 remain outside this result). Exact-title and formulation searches and a path check of the Kiwi and Davis corpora did not locate this construction.
