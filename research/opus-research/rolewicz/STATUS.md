# Four plane norms in one three-dimensional normed space (Rolewicz 1966)

AI-generated research draft, not peer reviewed.

**Verdict: NOT SOLVED.** No proof and no counterexample. Strong floating-point evidence says the answer to the question below is "no such four
norms exist" (four always fit). What is proved here is only the list of small lemmas in section 3; none of them decides a new class of quadruples.

## 1. Exact question

J. C. Álvarez Paiva, "An open problem in convex geometry", https://mathoverflow.net/questions/153824 (January 2014; read through the Stack
Exchange API on 22 December 2026: 0 answers, 5 comments):

> Is it possible to find four norms ‖·‖_k (1 ≤ k ≤ 4) on the plane such that a three-dimensional normed space containing four subspaces
> isometric to these normed planes does **not** exist?

> Is it possible to find four 0-symmetric convex bodies in the plane such that a three-dimensional 0-symmetric convex body containing four central
> sections linearly equivalent to these four bodies does **not** exist?

What the page says is known:
* Bessaga (Bull. Acad. Polon. Sci. 6 (1958) 97–101): "Given n > 2, it is possible to find N = N(n) norms on the plane such that an n-dimensional
  normed space containing N subspaces isometric to these normed planes does not exist." So already *finitely many* norms fail, not only a continuum.
* "Rolewicz mentions that it is not clear whether we can take N(n) = n+1."
* It adds the circle/square/hexagon/octagon test case (settled positively in the two earlier notes of this repository).
* Comment by Bill Johnson: the problem is stable, by compactness of the three-dimensional spaces in the Banach–Mazur distance. So one may assume
  the norms smooth and strictly convex, or polygonal.

The page does **not** mention the case of three norms. Three always fit by the elementary Auerbach argument (Lemma A); I found no attribution.
Rolewicz, "Plane sections of centrally symmetric convex bodies", Israel J. Math. 4 (1966) 135–138, publisher's abstract: "an example of three plane
convex centrally symmetric figures P1,P2,P3 such that no centrally symmetric 3-dimensional body has three *coaxial* central [sections] affinely
equivalent to P1,P2,P3". The full text was not available to me; the N(n)=n+1 remark is quoted from MathOverflow only.

Isometric norms can share one subspace, so only pairwise non-isometric quadruples matter; at most one of the four is a parallelogram.

## 2. Literature search (22 December 2026)

No solution found in: MathOverflow (answers, comments); OpenAlex (five phrasings; the 1966 paper has 0 recorded citations); Crossref; zbMATH Open (three
phrasings: only the 1958 and 1966 papers); arXiv API (two queries, no hits); Zenodo ("Rolewicz": one unrelated record); hexagonmath.org
("Rolewicz": "No works match"); two web searches, one of them with "2026". Not reached: MathSciNet, Google Scholar, full texts of Rolewicz 1966 and
Bessaga 1958, and Grünbaum, "On a problem of S. Mazur" (1958), which Rolewicz cites.

## 3. What is proved

Notation: K_i is the i-th unit disc, placed in a plane E_i of R^3 (no three planes share a line); K_i° is the dual unit disc in E_i*. "Compatible"
means that hull(K_1,…,K_4) ∩ E_i = K_i for all i. This is equivalent to: every φ in K_i° extends to a linear F on R^3 with |F| ≤ 1 on every K_j.

**Lemma A (three norms).** Any three norms have a common host. Take an Auerbach basis in each and put K_12, K_13, K_23 in the coordinate planes with these
bases on the axes. The projection of K_13 or K_23 to the xy-plane along e_3 is a segment [-e_i,e_i] ⊂ K_12, and similarly for the other planes. So the hull
M_min and the cylinder intersection M_max = {(x,y)∈K_12, (x,z)∈K_13, (y,z)∈K_23} both have the three prescribed sections.

**Lemma B (sandwich).** With M_min ⊂ M_max as in Lemma A, if K_4 ⊂ E_4 satisfies M_min ∩ E_4 ⊂ K_4 ⊂ M_max, then hull(M_min ∪ K_4) contains all four sections.
Proof. A point λm+(1-λ)k (0<λ<1) of the hull in E_4 has m ∈ E_4 ∩ M_min ⊂ K_4, so the section by E_4 is K_4. The hull lies in M_max, so the
coordinate sections do not grow. ∎ (Sufficient only: the numerics show it can fail for a particular choice of Auerbach bases.)

**Lemma C (three at a time).** Suppose the K_i agree on the six lines E_i ∩ E_j. Then the four are compatible iff every three of them are.
Proof. Fix φ ∈ K_i°. Its extensions form a line F_0 + s f_i, ker f_i = E_i. For j ≠ i the set I_j of s with |F_0+s f_i| ≤ 1 on K_j is a compact interval
(E_j ≠ E_i), and it is nonempty by Hahn–Banach in E_j, since φ has norm ≤ 1 on E_i ∩ E_j for both norms. By Helly on the line, the three intervals I_j
have a common point iff they meet pairwise. ∎

**Lemma D (a parallelogram forces an exact equation).** Let K_1 be a parallelogram in a compatible quadruple with the six lines distinct. Among the boundary points
v_12, v_13, v_14 of K_1 two, say v_1j and v_1k, lie (after a sign change) on one closed side, with supporting functional φ. An extension F of φ with |F| ≤ 1 supports K_j at v_1j
and K_k at v_1k. Hence if K_j, K_k are smooth, their (unique) normalised supporting functionals at v_1j and v_1k take the same value on the line E_j ∩ E_k. ∎
Consequence: no recipe that places the four discs independently, using only slack in inequalities, can prove the theorem; some intermediate-value
or extremal step must couple different discs.

**Lemma E (no all-orthogonal position).** Let P_i be projections of R^3 onto E_i along d_i, any three of the d_i independent. Rescale so that d_1+…+d_4 = 0, and let
f_i satisfy ker f_i = E_i, f_i(d_i) = 1. Then Σ_{j≠i} f_i(d_j) = -1. So for each i some d_j (j ≠ i) is not in E_i, and the trick of Lemma A (every
projected neighbour is a segment) cannot work for four planes in this position. ∎

**Lemma F (a family of affine hexagon-like positions).** Let K be C^∞ and strongly convex, 0 < t < 1, p ∈ ∂K, and let q be the point of ∂K after p, before -p, with
‖p-q‖ = 2t; put e = (p-q)/(2t), m = (p+q)/2, and Φ(p) = 2·area(0pq) + area(cap of K cut off by pq). Then dΦ = 2t[de,m], where [ , ] is the determinant, so the support line of K
at e is parallel to m exactly at the critical points of Φ; there are at least two for each t. Proof. area(0pq) = ½[p,q] = t[e,m], and the sector area Sec satisfies
dSec = ½[q,dq]-½[p,dp] = -t(d[e,m]-2[de,m]); add. The point q depends smoothly on p by the implicit function theorem, since the supports at q and e are not
parallel. Φ is periodic. ∎ (t = 1/2 gives the inscribed affine regular hexagons.)

## 4. Numerical evidence (floating point only, no certificates)

`batch.py` places four random discs (random polygons, regular 2m-gons, inscribed polygons, polygons close to regular ones) by sequential linear programming.
* 109 random quadruples (seed 11): all embedded, each from the first random start, violation below 2e-6. A rerun on 10 quadruples (seed 3) agreed.
* The same 109 also embed in the stronger, self-dual form "all four planes are 1-complemented": contractions T_ij : X_i → X_j that form an 8×8 matrix of
  rank ≤ 3 with identity diagonal blocks (`proj.py`).
* In the fixed cuboctahedral position (E_i = the four hexagon planes, an inscribed affine regular hexagon of each K_i glued to the cuboctahedron, only 4 free
  parameters) all of roughly 90 random quadruples fitted to 2e-6, except one that stopped at 3e-6 (`cubo.py` plus a restart loop). This is tight when parallelograms occur, as Lemma D predicts.
* Lead: in the position of 5.2 with (±R,0) on K_1,K_2 and (±S,0) on K_3,K_4, the Lemma F hexagons (support at e parallel to m, t = 1/R resp. 1/S)
  gave a compatible placement for 25 of 25 quadruples after a coarse search over R, S, the pairing and the reflections (`python rs.py 1 b`).
* Five norms: 12 of 12 random quintuples embedded in the plain sense. The 1-complemented form was also reached for most random quintuples, but not all within 12 starts. So a disproof with five norms was not found either.
Command: `python batch.py SEED SECONDS N` (numpy, scipy). Expected: "not embedded 0" and "1-complemented form failures 0" for N = 4.
`check_earlier_notes.py`: both explicit circle/square/hexagon/octagon bodies of the earlier notes are confirmed numerically (output 1.0 and about 1e-16).
The general perturbation theorems of those notes were read but are not used here and were not refereed.

Dimension count for smooth discs: glued quadruples form a 9-parameter family; the 1-complemented ones, by contact equations, a 5-parameter family (4 equations: for each i the
three crossing functionals F_ij must have a common kernel direction d_i). For five norms the second count is 1, for six it is negative. This is a heuristic.

## 5. Routes that failed, with the obstruction

1. *Decoupled choice* (each disc gets a canonical hexagon, independent of the others): max-area or min-area affine hexagon, or a hexagon maximising
   cap/triangle ratio, cap area or the Φ of Lemma F. All fail numerically (ratio about 1.1 to 1.5 instead of 1), and Lemma D explains why. Lemma F hexagons at the fixed value t=1/2
   also failed in most trials, but there not all critical points were tried.
2. *A tempting false lemma.* In the position E_1:(x,u,u), E_2:(x,-u,u), E_3:(u,y,u), E_4:(-u,y,u) with (±1,±1) on every disc, the crossing functionals look harmless when the support
   slopes of the four discs are within a factor 2. Wrong: the condition is two-sided. If K_1 is a parallelogram with e as a vertex, the slopes of K_3, K_4 are forced exactly.
3. *Extremal position.* Maximising Σ log det(Q_iA_i) under ‖Q_jA_i‖ ≤ 1 (rank-3 operators) has value 0 iff the 1-complemented form exists. The maximum found was 0 for most random
   quadruples, but the ascent also stopped at points with negative value (about -0.04) that survived repeated perturbation and restart. So first-order (KKT) conditions alone
   seem unable to prove existence; one needs information on the global maximum.
4. *Three discs in a fixed Auerbach position, then fit the fourth* (Lemma B): 6 contact equations in 6 unknowns, but K_4 ⊂ M_max can fail away from the contact points; it
   failed for some Auerbach bases and worked for others.
5. *Two coaxial pairs or a coaxial triple*: blocked in general by Rolewicz's coaxial example.
6. *Degree theory on contact equations*: the Euclidean quadruple is a degenerate base point (a 5-dimensional solution set times rotations), and in the l1 model case the solutions are
   the critical points of a function on a circle, so the signed count is 0. Also, contact equations do not give the inclusions when one disc is flat and its neighbour curved at a crossing.

## 6. Suggested next step

Prove that the global maximum in 5.3 is 0, or find a slice of the 5-parameter family with an odd, homotopy-invariant number of solutions that also controls the inclusions
(perhaps for polygons, where the inclusions are finitely many inequalities). The first untested-by-proof case is "one parallelogram and three arbitrary norms".
