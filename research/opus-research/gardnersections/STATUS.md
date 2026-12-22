# Status: written proof complete for one version (AI-generated research draft, not peer reviewed)

Question: Gardner, Geometric Tomography, Problem 7.6 and its generalisations (quoted with links in PROOF.md, Section 0).

| version | status |
|---|---|
| R^n, all n>=4, mean width (V_1) of central hyperplane sections | DISPROVED: PROOF.md, Theorem 1; non-congruent pair: Theorem 2 |
| R^n, n>=4, V_i of central hyperplane sections, 2<=i<=n-2 (incl. surface area) | open, no sign change found; obstacle in PROOF.md 9.2 |
| k-dimensional sections, k<=n-2 | method does not apply (overdetermined), 9.3 |
| lifting a pair from R^3 | no lifting found, 9.4 |
| projections | known positive (Alexandrov) |
| one body a ball | open; only local uniqueness near the ball (Prop. 9.1), method silent otherwise |

Not refereed. Steps to read first: PROOF.md Section 10. Files: PROOF.md, check_sign.py (floating-point evidence only).

Record of failed attempts (i>=2): long-body limit gives a body-independent multiplicative convolution whose determinant has the ball's sign;
ellipsoids, random bodies of revolution and simplex searches gave no numerically converged sign change. Earlier apparent sign changes were artefacts
(truncation too small, or null-space orientation fixed by a polynomial fit instead of exact derivatives at the equator).
