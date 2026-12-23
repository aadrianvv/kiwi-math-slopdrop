# Referee report: poscomm/PROOF.md (Problem 17 of arXiv:2410.00416)

*AI-generated referee report on an AI-generated draft. Not a substitute for human peer review.*
Version reviewed: PROOF.md, sha256 `c8dc23ab…d8d`. 23 December 2026.

## Verdicts

| Part | Verdict |
|---|---|
| Source reading | **correct** |
| Theorem 1: lattice and operator properties (Lemma 1, C) | **correct** |
| Theorem 1: Lemma 4 (triangularity) | **correct** |
| Theorem 1: finite lower bound (Lemma 2 steps 2–5, Proposition 3) | **correct** |
| Theorem 1: union bound (Lemma 2 steps 1 and 6) | **correct** |
| Theorem 1: assembly | **correct** |
| Theorem 2 | **correct** |
| Priority | **no earlier answer found**, within the limits in section 7 |

I assumed there was an error and rederived every step by hand. I found no gap. The points in section 6 are wording only.
Theorem 1 rests on the hand proof. No computation reaches its parameters, and none of mine confirms the theorem itself.

## 1. The problem

- Problem 17 is quoted verbatim. "Banach lattice" is unrestricted: no order continuity, no classical space, no scalar field stated. One bad lattice therefore answers the question as posed.
- The comments in the list mention only: quasinilpotency is necessary (Drnovšek, Gao); positive compact operators on separable L^p are commutators of positive operators; a technical sufficient condition on ℓ^p.
- No theorem of arXiv:1707.00882 (arXiv v1 read; not the Studia text) contradicts Theorem 1:
  - *Theorem 3.1* (nilpotent C, projection property): applies to each C_n, with no uniform norm bound. C itself is not nilpotent.
  - *Theorem 4.1* (Σ√c_ij < ∞): stated on ℓ^p. Its proof would work on E too, but Σ√c_ij = ∞ here. Otherwise it would give a pair that Theorem 1 excludes.
  - *Theorem 5.3*: needs an order Pełczyński decomposition, and its factor B is a non-compact shift. PROOF.md claims nothing about non-compact pairs.
- Complex scalars change nothing. Positive operators are given by the same nonnegative matrices.
- The answer is negative for "every Banach lattice". It leaves ℓ^p and L^p open, and PROOF.md says so. The people who posed the problem may care most about those spaces.

## 2. Lattice and operator

- **Norm.** ‖u‖ is a maximum of ⟨g,|u|⟩ with g ≥ 0, and the one-point sets make it a norm. It is monotone in |u|. The ℓ²-sum of finite-dimensional lattices is a reflexive Banach lattice.
- **Lemma 1.** (a) holds because C_0 shifts k to k+1 and C_0^R = 0. (b) and (c) use that a transversal has one point per group, and that path counts are 0 or 1.
- **Compact.** Block norms are ≤ 1/n → 0, and H is a norm-convergent series of rank-one operators.
- **Quasinilpotent.** Nilpotency indices are unbounded, so an argument is needed, and it is given. C is block upper triangular for Q_n, Q_n′. The first corner is nilpotent. The norm of the second is ≤ 1/(n+1) + a tail of Σ2^{−i}. So r(C) = 0.

## 3. Lemma 4

- **Hypotheses.** One of A, B compact; A, B ≥ 0; C ≥ 0; all C(i,i+1) > 0. **Conclusion.** A and B are upper triangular.
- **Restriction to T.** An entry below the diagonal puts j, …, i into one strongly connected class T of A+B. Every intermediate index of a product between points of T lies in T. So the compressions to T satisfy the same identity, and C_T ≠ 0.
- **Perron vectors.** J = GKG is compact with strictly positive entries, so r(J) ≥ J(x,x) > 0. Krein–Rutman gives u and φ, strictly positive in every coordinate.
- **Case K = A_T.** KG²w = KG·J·u = ρw with w = KGu. So φ(ZGw) = 0, where Gw = ρu, and Z = 0.
- **Case K = B_T.** φ′G²K = ρφ′ with φ′ = φGK, and φ′G = ρφ. So Zu = 0 and Z = 0. The signs of Z are right in both cases.
- **End.** K commutes with G, hence with D_T, so C_T = 0, a contradiction.
- **Agreement with known results.** This is the Gao / Drnovšek theorem for ideal-irreducible operators. The source uses it the same way in Example 4.3.
- **Compression to blocks.** For triangular A, B and an interval block, P_nABP_n = (P_nAP_n)(P_nBP_n) exactly. Band projections are contractive, so norms do not grow.

## 4. The finite lower bound

- **Same edge, same copy, both diagonals.** Lemma 2 gives one copy in which *every* edge has off-diagonal sum ≤ 1/2. Vertices of that copy are coloured by the *pair* of intervals of (a_xx, b_xx), at most (8M²+1)² < R colours. So one edge has both differences < 1/(8M). The total is ≤ 1/8 + 1/8 + 1/2 < 1.
- **Types.** If z ∈ D[x] and z ≠ x, y, then y ∉ D[z], by uniqueness of paths. In type II some B(z,y) > 3/(16Mq), using A(x,z) ≤ M and |D[x]| ≤ q.
- **Test vector.** ‖u‖ > t uses only ‖A‖ ≤ M (type I) or ‖B‖ ≤ M (type II), tested against 1_S. S is in F⁺, so this is the same norm. Constants 3s/(128qM) and 3s/(128M²q²) are right.
- **S′ independent of S.** Only ‖B‖ ≤ M is used, through "good". The factor 1/(mq) in the mean needs π(j,i) distinct in i. They lie in different copies, so they are. Means are M/m and 1/m.
- **S′ = S.** g_{S,k} splits into pieces supported on D[ω_i]. Type II: every term is 0. Type I: the i = j terms are 0 because ψ_j is cut off on D[ω_j]. The rest is decoupled by a random split. For fixed I the points inside and outside I are independent, and ψ_j depends on ω_j only.
- **Is the net independent of the randomness?** Yes. Entries are ≤ M for *every* F, so the grid 𝒢 is fixed before F is drawn. The error is controlled entrywise, which is all (2.1) needs. The rounded matrices satisfy the *same* bound ‖·‖ ≤ M, because 0 ≤ Ã ≤ A and the norm is a lattice norm. No operator-norm approximation is needed.
- **Tail bound.** (α) events are independent in l. (β) and (γ) are handled by exposing the S_l forwards and backwards. With p_1, Lp_2 ≤ e^{−9} the total is 3·2^L·e^{−3L}, and 3 − log 2 > 2.3.
- **Parameters.** s = ⌈700M²q²⌉ is fixed first; then m → ∞. The powers of m are N·m^{−16}, 2^s·m^{−4} and L·m^{−16} with L ~ m³. All tend to 0, although the bound as written (exponent 4) needs m larger than about 2^{s/4}. `check_constants.py` checks (in logarithms, over a parameter grid) that m = 464M²q²R·2^s suffices.
- **Union.** exp(2N² log(16M²N+1)) against exp(−2.3N³). Correct.
- **Normalisation.** (cA, B/c) is used to equalise norms. No reduction modulo identity or polynomials is made, and none is needed: the bound covers all pairs of norm ≤ M.

**Does it prove too much?** No.
- With D = diag(R − colour) and B(x,y) = C_0(x,y)/(D(x,x) − D(y,y)) one has [D,B] = C_0 at cost at most R − 1. Proposition 3 gives a lower bound of about (√R − 1)/8 for ‖A‖‖B‖. These are consistent.
- *Paths.* Their chromatic number is 2, so an edge with nearly equal diagonals need not exist. In fact the solution of Proposition 5 has diagonal blocks 1+T, T alternating along the path. That solution is a series in C_0 with bounded coefficients, so it has cost ≤ 3.1·152 in *every* lattice norm with ‖C_0‖ ≤ 1, including the write-up's norms. Lemma 2 still holds for paths; only the colouring step fails.

## 5. Theorem 2

- **Proposition 5.** All four blocks recomputed: 0, 1, [P,Q] = S_n, 0. Signs, triangularity and constants are right: h(576) < 6.44, h′(576) < 0.0121, 576·3.1 = 1785.6 < 2304, total 151.44 < 152.
- **Transfer.** Φ_v is multiplicative on upper triangular matrices, so zeros and non-monotone weights cost nothing. ‖Φ_v(M)‖ ≤ |M|_W on every ℓ^p. This replaces the monotonicity used in drnovsek/PROOF.md. The present proof is self-contained and does not depend on that note.
- **Assembly.** W_k is nonincreasing, and w_i ≤ W_k also at i = y_{k−1}. Gaps are 38W_k and 36W_k. All commutator blocks recomputed. ‖B‖ ≤ 4.1. Block norms of A tend to 0, so A is compact for all p including 1, ∞ and c_0.
- **Reruns.** `check_shift.py` and `check_lattice.py` end in OK and give the numbers stated in PROOF.md.
- **Independent test** (`check_thm2.py`, mpmath, 120 digits, h via triangular square roots instead of the series). Proposition 5 for n ≤ 24. Assembly for four sequences: zeros in random order, alternating large and small, zeros followed by a jump, zero operator. Error ≤ 1e-120, no negative entry, ‖B‖ ≤ 2.5, block norms of A decreasing as claimed.

Remark 5.1 (not part of the theorems) is a sketch. Its argument is sound as far as I can see.

## 6. Suggested wording fixes (none is a gap)

1. Section 8 refers to STATUS.md for the search details. That file is out of date and does not contain them. Fix the reference.
2. Lemma 2: state the order of choice "M, R, Γ_0, q, then s, then m, then L". Say also that the factor 2^s in p_1 is harmless because s is fixed before m. (With the true exponent ρ_I/4 ≥ 4q instead of 4, a much smaller m would do. This is not needed.)
3. Remark (2): the proof of the source's Theorem 4.1 also works on E. Say that C violates Σ√c_ij < ∞, rather than only that the theorem is about ℓ^p.
4. Step 1: say explicitly that Lemma 1(d) gives entries ≤ M for every F. This is why the grid does not depend on F.
5. The headline should keep saying that the counterexample is a specially built lattice, with ℓ^p and L^p open.

## 7. Attempt to defeat Theorem 1 numerically

These are local searches in floating point, so they give upper bounds on the minimal cost only.

**Single graphs, classical norms** (`hyb.py`; minimal ‖A‖‖B‖ found for [A,B] = C_0/‖C_0‖):

| Graph | ℓ^∞ | ℓ¹ | ℓ² |
|---|---|---|---|
| path, n = 3, 4, 5, 6 | 1.618, 2.414, 3.212, 3.886 | 1.618, 2.414, 3.212, 3.886 | 1.52, 2.34, 3.48, 3.83 |
| path, n = 8, 10, 12, 16 | 5.37, 6.12, 7.57, 8.8 (residual 3e-4) | 5.18, 8.2, 8.0, not found | 5.41, 5.64, 6.15, 7.02 |
| 5-, 7-, 9-cycle | 1.00, 1.00, 1.00 | 1.00, 1.00, 1.00 | 1.13, 1.08, 1.06 |
| binary tree, 7 and 15 vertices | 1.618, 2.27 | 1.618, 2.7 | 1.48, 1.93 |

- Values for paths with n ≤ 6, cycles, and the 7-vertex tree in ℓ¹ and ℓ^∞ were polished to residual below 1e-6. The others come from a penalty method with a smoothed norm (residual up to about 3e-4).
- **The cost stays small in every classical norm I tried.** For paths it still grows slowly at n = 16. Theorem 2 bounds it for all n.
- For cycles no growth is possible in any norm of the write-up: the trivial solution costs at most (number of colours − 1) = 2. A growing cost needs a growing chromatic number, together with large girth. That is out of computational reach.
- So this evidence neither supports nor refutes Theorem 1. It does not bear on the theorem's parameter range.

**Norms of the write-up's type** (`relocation.py`; 7-cycle, L = 60 random transversals). In ℓ^p one can create C_0(x,y) at bounded cost by routing it through a point z in another copy: A(x,z) = 1, B(z,y) = 1, for one edge in every copy. Lemma 2 says this must be expensive in E(F). Lower bounds for ‖A‖‖B‖ (it is 1 in every ℓ^p):

| s | 4 | 8 | 16 | 32 | 64 | 128 |
|---|---|---|---|---|---|---|
| m | 30 | 30 | 30 | 30 | 60 | 120 |
| next copy | 6 | 18 | 35 | 117 | 330 | 1323 |
| next group | 6 | 18 | 35 | 126 | 330 | 1350 |
| random copy | 6 | 18 | 35 | 126 | 345 | 1350 |

This is the mechanism the proof relies on, visible at small size. It tests three explicit devices, not all pairs (A,B).

`check_edges.py`: (1.1), vanishing of the self-terms and the edge identity hold on 3000 random acyclic graphs with unique paths.

## 8. Priority

No earlier answer to Problem 17 found.
- **Works citing arXiv:1707.00882 (OpenAlex: 4).** arXiv:2512.22988, 2501.03733, 2311.05329 and the problem list itself. None treats the problem; I text-searched the first two.
- **Works citing arXiv:2410.00416 (OpenAlex: 13).** Titles read. They treat Problems 13, 22, 23, 25, 26, 29, 30 and others, not 17. The abstract of the November 2026 "Notes on some recently posed questions" (Zenodo 24409674) mentions only Problems 13 and 23 of the list.
- **arXiv listings.** Drnovšek, Kandić, and abstract searches on positive commutators, commutators in Banach lattices, positive operators with compactness. Author listings for Marcoux, Radjavi and MacDonald were short (3, 4 and 1 papers, none after 2017), so probably incomplete.
- **zbMATH Open.** Two keyword queries (5 and 7 hits, titles read).
- **Zenodo keyword searches; general web search; web search restricted to hexagonmath.org and zenodo.org.** Nothing relevant. The Hexagon search page was not queried.

**Not reached or not done.** Studia Math. published text; MathSciNet and Google Scholar; an arXiv author listing for N. Gao (the query returned nothing, which is not informative); Erdős 1959 (the theorem is standard); embargoed Zenodo deposits. A solution under different wording could have been missed.

## 9. Not checked

- No formal verification. Lemma 2 cannot be tested at its real parameters.
- The numerical searches are heuristic and prove nothing about minimal costs.

## 10. Files

`check_thm2.py` (about 1 minute), `check_constants.py`, `check_edges.py`, `relocation.py` (about 1 minute); `cost.py`, `smooth.py`, `hyb.py` (search code: `hyb.py paths`, `hyb.py graphs`). All need numpy; the searches need scipy; `check_thm2.py` needs mpmath.
