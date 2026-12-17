# Eight generic forms in six variables, common degrees 4–11

**Theorem.** Over characteristic zero, the Hilbert series of a quotient by eight generic forms of the same degree \(d\) in six variables is the positive truncation of \((1-z^d)^8/(1-z)^6\) for each \(d=4,\ldots,11\). This is a finite-degree certificate, not a result for all common degrees.

For comparison, [Fröberg–Hollman](https://staff.math.su.se/shapiro/ProblemSolving/Fr%C3%B6bergHollman.pdf#page=7) cover \(d=2,3\) in six variables and \(d=1\) is elementary. [Nicklasson](https://arxiv.org/abs/1502.06762) covers quartics in five variables. We did not locate the exact six-variable range stated here in a targeted literature check.

## 1. Why the two ranks suffice

Write \(S=k[x_1,\ldots,x_6]\), let \(t_0\) be the first degree where the signed series coefficient is nonpositive, and write \(K_\bullet\) for the Koszul complex on the eight generic forms. In these eight cases \(t_0<3d\) by the exact coefficient calculation in the certificate. For \(t\le t_0\), the generic pair boundary \(\partial_2:(K_2)_t\to(K_1)_t\) is injective. To certify this, specialize to two disjoint groups of three variables, each with its three pure \(d\)-th powers and a balanced monomial of degree \(d\) (exponents differing by at most one). In each group the pure powers are a regular sequence, so the Koszul homology after adjoining the one extra monomial is concentrated in indices zero and one. The first possible total degree of \(H_1\) is \(2d-\lceil d/3\rceil\), because a monomial annihilating the extra has to reach exponent \(d\) in some coordinate upon multiplication. For the disjoint tensor product, \(H_2\) therefore begins no earlier than \(4d-2\lceil d/3\rceil\ge3d\). As \(K_3\) is zero below \(3d\), this specialization gives the injectivity, and a nonzero minor transfers it to generic tuples.

Below \(3d\), Euler's identity now gives \(\dim H_0(t)-\dim H_1(t)\) equal to the signed coefficient. Thus the claimed dimension at \(t_0-1\) is equivalent to \(H_1(t_0-1)=0\). This vanishing descends: if \(b\in(K_1)_t\) is a first cycle with \(t\le t_0-2\), vanishing in degree \(t+1\) gives \(x_i b=\partial_2w_i\). Injectivity in degree \(t+2\) implies \(x_iw_j=x_jw_i\). Since \(K_2\) is free over \(S\) and the distinct variables are relatively prime, these identities imply \(w_i=x_iw\) for one \(w\); then \(b=\partial_2w\). Conversely, \(H_0(t_0)=0\) ascends in the graded quotient, so that one additional rank suffices.

## 2. Exact rank fixtures

Use the integral monomial basis of \(R=\mathbb Z[x_1,\ldots,x_6]/(x_1^d,\ldots,x_6^d)\). In [the certificate](froberg-six-eight-direct-fixtures.py), the two extra forms are specified by a fixed binary recurrence. The two-column multiplication \(R_{t-d}^2\to R_t\) is computed over \(\mathbb F_2\); any witnessed nonzero minor is also nonzero over characteristic zero. In dimensions below it gives the desired upper bound in degree \(t_0-1\) and full rank in degree \(t_0\). Section 1 gives the reverse bound and all remaining degrees.

For \(9\le d\le11\), the verifier uses a cyclic grading with variable weights \(0,1,\ldots,5\bmod 7\) and the extra forms in grades zero and one. A target block of grade \(g\) receives source grades \(g\) and \(g-1\) for the two columns, and **every** block is counted. Exponent packing in base 32 has no carries as \(2d-2<32\); the lookup truncates outside the box.

| \(d\) | \(t_0\) | \(\dim H_0(t_0-1)\) |
|---:|---:|---:|
| 4 | 10 | 154 |
| 5 | 13 | 440 |
| 6 | 16 | 1056 |
| 7 | 20 | 56 |
| 8 | 23 | 642 |
| 9 | 26 | 1890 |
| 10 | 29 | 4180 |
| 11 | 32 | 8008 |

Run `python3 froberg-six-eight-direct-fixtures.py` to reproduce both ranks in all eight cases.
