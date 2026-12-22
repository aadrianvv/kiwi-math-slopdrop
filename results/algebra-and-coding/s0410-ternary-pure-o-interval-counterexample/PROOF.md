# The Interval Conjecture for pure O-sequences fails already in three variables

Research proof, 19 December 2026.

**Theorem.** The vectors
\[
 (1,3,6,10,15,21,23,\mathbf{17},10,4),\qquad
 (1,3,6,10,15,21,23,\mathbf{19},10,4)
\]
are pure \(O\)-sequences, but their coordinatewise midpoint, with \(18\) in degree \(7\), is not. Hence the Interval Conjecture for pure \(O\)-sequences fails in codimension three, and three is the first codimension where it fails.

The exact conjecture is [Boij–Migliore–Miró-Roig–Nagel–Zanello, Conjecture 4.1, printed p.19](https://arxiv.org/pdf/1003.3825#page=26), posted in 2010 and published in 2012. Their [Proposition 4.5](https://arxiv.org/pdf/1003.3825#page=33) proves it in codimension two; codimension one is automatic. [Constantinescu–Varbaro, Remark 1.10 (2012 preprint)](https://www.matteovarbaro.com/hvectorsmatroids.pdf#page=6) gave the prior four-variable counterexample. [Migliore–Nagel–Zanello, discussion before Example 2.17](https://academicweb.nd.edu/~jmiglior/MNZ5POSexp.pdf#page=8) explicitly distinguish the remaining three-variable question from that counterexample. Targeted searches on the ternary question and these exact sequences found no prior ternary counterexample. This is not a claim about the interval conjecture for arbitrary (not necessarily monomial) level Hilbert functions, nor a minimum socle-degree or type assertion.

## Exact fiber certificate

A pure monomial order ideal consists of all divisors of its maximal monomials, which have a common degree. The proposed fiber has \(h_1=3\), \(h_9=4\), and no higher nonzero degree. Any realization therefore has exactly four distinct maximal degree-nine monomials using only three variables. In coordinates, write a facet as \(a=(a_x,a_y,a_z)\) with nonnegative integer entries summing to nine. For each degree \(q\), let
\[
 D_q(a)=\{b\in\mathbb Z_{\ge0}^{3}:\ |b|=q,\ b_\ell\le a_\ell\text{ for }\ell=x,y,z\}.
\]
Then \(h_q=|\bigcup_{a\in F}D_q(a)|\) for the quartet \(F\) of facets. For instance, the endpoint counts can also be evaluated by inclusion–exclusion with the coefficient in degree \(q\) of \(\prod_\ell(1+t+\cdots+t^{\min_{a\in J}a_\ell})\) for each nonempty subfamily \(J\subseteq F\).

There are \(55\) possible facets and \(\binom{55}{4}=341{,}055\) possible unordered quartets for the three labeled variables. The [standalone exact replay](boij-migliore-miro-roig-nagel-zanello-ternary-interval-replay.js) iterates these quartets by strictly increasing facet indices. For \(h_q\) it writes the finite sets \(D_q(a)\) as bit masks in the list of degree-\(q\) triples, takes their bitwise union, and counts the set bits. It first filters \(h_8=10\) (103,545 quartets), then \(h_6=23\) (12 quartets). Their complete census is:
 
| \(h_5\) | \(h_7\) | Number of quartets | Facet representative |
|---:|---:|---:|---|
| 21 | 17 | 3 | \((0,3,6),(2,5,2),(4,1,4),(6,3,0)\) |
| 20 | 18 | 6 | \((0,3,6),(2,5,2),(3,2,4),(6,3,0)\) |
| 21 | 19 | 3 | \((0,0,9),(2,2,5),(2,5,2),(5,2,2)\) |

Each row is one orbit under permuting the three coordinate variables. In the first row the only possible coordinate permutations preserve \(y\), because the two zero coordinates among the support-two facets occur at \(x,z\); their interchange preserves the quartet. The middle row has the same restriction but that interchange does not preserve \((3,2,4)\), so its stabilizer is trivial. The last row fixes \(z\) because its unique pure power is \(z^9\), and swapping the other two coordinates preserves the quartet. These stabilizers give orbit sizes \(3,6,3\) and exhaust the corresponding counts.

The first and last representatives give exactly the two full vectors in the theorem by direct divisor counting (also checked in the replay). The fiber requires \(h_5=21\), which already forces all lower entries to be maximal; the only quartets with \(h_7=18\) instead have \(h_5=20\). Thus the midpoint has no pure realization. The argument is characteristic-independent.

## Scope: the midpoint nevertheless is level

In the divided-power inverse system write \(X^{[a]}=X_x^{[a_x]}X_y^{[a_y]}X_z^{[a_z]}\), so differentiation by a monomial of exponent \(\gamma\) subtracts \(\gamma\) with coefficient one (or gives zero). Generate a module in degree nine by the monomials of exponents \((0,3,6),(2,5,2),(6,3,0)\), and the binomial
\[
           X^{[(4,1,4)]}+X^{[(0,2,7)]}.
\]
It is the inverse system of a level algebra of socle degree nine and type four over every field. For each degree \(q\), first remove the union \(I_q\) of ordinary monomial divisors of the three monomial generators. For every \(\gamma\ge0\), \(|\gamma|=9-q\), the residual support of the binomial derivative is the nonnegative part of \(\{(4,1,4)-\gamma,(0,2,7)-\gamma\}\) outside \(I_q\). This gives:

| \(q\) | \(|I_q|\) | distinct singleton supports | two-element supports |
|---:|---:|---:|---:|
| 5 | 15 | 6 | 0 |
| 6 | 16 | 7 | 0 |
| 7 | 12 | 6 | 0 |
| 8 | 7 | 2 | 1 |
| 9 | 3 | 0 | 1 |

All the distinct nonempty residual supports are disjoint in each row. For example, at \(q=8\) the singletons are \((4,1,3),(3,1,4)\), and the pair is \(\{(4,0,4),(0,1,7)\}\). Thus the displayed counts sum to ranks \(21,23,18,10,4\) in degrees five through nine, in every characteristic. Degree five is full and its contractions span every lower degree. This gives exactly the midpoint, so the counterexample does not refute the interval property for general level Hilbert functions.
