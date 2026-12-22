# Michael's nowhere-zero selection problem: a counterexample for finite deficiency

*AI-generated research draft. It has not been peer reviewed.*

## The question

E. Michael, *Some Problems*, Chapter 17 of *Open Problems in Topology* (J. van Mill and G. M. Reed, eds., North-Holland 1990), p. 275
([scan](https://staff.fnwi.uva.nl/j.vanmill/papers/papers1990/opit.pdf)), problem 395:

> **Question 3.2.** Let X be paracompact, Y an infinite-dimensional Banach space, and φ: X → F_c(Y) l.s.c. with each φ(x) a linear subspace of
> deficiency one (or of finite deficiency) in Y. Must φ have a selection f such that f(x) ≠ 0 for every x ∈ X?

There, F_c(Y) is the family of nonempty closed convex subsets of Y; φ is *l.s.c.* if {x : φ(x) ∩ V ≠ ∅} is open in X for every open V in Y; a
*selection* is a continuous f with f(x) ∈ φ(x) for all x. "Deficiency" is not defined in the text; it is the usual dim Y/φ(x). Michael adds
(p. 275) "my conjecture is that all three answers are negative", and (3.5) that the question is open even for compact metric X.
V. Gutev, *Selections and higher separation axioms*, Questions Answers Gen. Topology 38 (2020), 1–42, repeats it as Question 32, p. 37
([journal](https://www.jstage.jst.go.jp/article/qagt/38/1/38_1/_pdf/-char/en), [arXiv:1805.07638](https://arxiv.org/abs/1805.07638)).

## Verdict

* **"Of finite deficiency": the answer is NO.** Theorem A. The base is the Hilbert cube, Y can be any separable infinite-dimensional Banach
  space (for example l_2), and only two values of the deficiency occur: 0 and 1, or, if one wants proper subspaces, 1 and 2.
* **"Of deficiency one": the answer is YES when Y is separable** (Theorem B, for any paracompact Hausdorff X and any constant finite
  deficiency). **For nonseparable Y it is not settled here.** Proposition C is a small positive result in that direction.

So the variation of the deficiency, not its size, causes the failure. Not claimed: anything about constant deficiency one in general
nonseparable Y; so the problem as printed is answered only in its finite-deficiency form.

Scalars are real. l_2-norms are ‖·‖_2, l_1-norms ‖·‖_1.

---

## Theorem A (counterexample)

**Theorem A.** Let Y be a separable infinite-dimensional Banach space and let

  X = { y = (y_j)_{j≥1} ∈ R^N : Σ|y_j| ≤ 1 } with the topology of coordinatewise convergence.

X is compact and metrizable (a closed subset of [−1,1]^N; it is a Hilbert cube, by Keller's theorem). There is an l.s.c. φ: X → F_c(Y) such
that every φ(y) is either Y or a closed hyperplane through 0, and every selection of φ has a zero.

**Corollary.** There is also such a φ whose values all have deficiency 1 or 2. *(Take a closed hyperplane Y_0 of Y through 0, apply Theorem A
to Y_0, and regard the values as subspaces of Y. Lower semicontinuity is preserved because V ∩ Y_0 is open in Y_0 for V open in Y.)*

### Construction

Put C_j = 2^j. Let (e_j, e_j*) be a Markushevich basis of Y with ‖e_j‖ = 1: e_i*(e_j) = δ_ij, the span of the e_j is dense in Y, and the
functionals e_j* separate the points of Y. Every separable Banach space has one (Markushevich 1943). No bound on ‖e_j*‖ is used. For Y = l_2
take the unit vectors.

Call y ∈ X **active** if ‖y‖_1 = 1 and there is u ∈ Y* with u(e_j) = C_j y_j for all j. Such u is unique, by density of the span; call it u_y. It is
nonzero because y ≠ 0. Let

  φ(y) = ker u_y if y is active,  φ(y) = Y otherwise.

(For Y = l_2 the condition reads: ‖y‖_1 = 1, Σ 4^j y_j² < ∞, and φ(y) is the orthogonal complement of (2^j y_j)_j.)

If ‖y‖_1 = 1 and y has finite support, then y is active, with u_y = Σ C_j y_j e_j* (a finite sum).

**(1)** If y is active then ‖u_y‖ ≥ 1. Indeed ‖u_y‖ ≥ |u_y(e_j)| = C_j|y_j| for all j, so 1 = Σ|y_j| ≤ ‖u_y‖ Σ 2^{-j} = ‖u_y‖.

### φ is l.s.c.

X is metrizable, so it suffices to show: if y^n → y in X and v ∈ φ(y), then d(v, φ(y^n)) → 0. (If {φ ∩ V ≠ ∅} were not open, there would be
v ∈ φ(y) ∩ V and y^n → y with φ(y^n) ∩ V = ∅.) It is enough to find, in every subsequence, a further subsequence for which this holds. If
y^n is not active, the distance is 0. So assume that all y^n are active and write u_n = u_{y^n}. Then

  d(v, φ(y^n)) = |u_n(v)| / ‖u_n‖.

By (1), after passing to a subsequence, ‖u_n‖ → R with 1 ≤ R ≤ ∞.

*Case R = ∞.* The functionals w_n = u_n/‖u_n‖ have norm 1 and w_n(e_j) = C_j y^n_j/‖u_n‖ → 0 for each j, since |y^n_j| ≤ 1. The span of the
e_j is dense, so w_n(v) → 0 for every v ∈ Y.

*Case R < ∞.* Let ‖u_n‖ ≤ R+1 for all n. Then |y^n_j| ≤ (R+1)2^{-j} for all n, j. By dominated convergence ‖y‖_1 = lim ‖y^n‖_1 = 1. Moreover (u_n)
is bounded and u_n(e_j) → C_j y_j for each j, so (u_n) converges pointwise on the dense span of the e_j, hence on Y, to some u ∈ Y* with
u(e_j) = C_j y_j. So y is active and u = u_y. As v ∈ φ(y) = ker u_y, we get |u_n(v)|/‖u_n‖ → |u_y(v)|/R = 0. ∎

### φ has no nowhere-zero selection

Suppose f: X → Y is continuous, f(y) ∈ φ(y) and f(y) ≠ 0 for all y. The closed sets

  Z_N = { y ∈ X : e_j*(f(y)) = 0 for j = 1,…,N }

decrease and have empty intersection, because the e_j* separate points and f has no zero. X is compact, so Z_N = ∅ for some N. Fix it. Let

  B = { y ∈ R^N : Σ_{j≤N}|y_j| ≤ 1 } ⊂ X (add zeros),  g: B → R^N, g(y) = (e_1*(f(y)),…,e_N*(f(y))).

On B the topology of X is the Euclidean one, so g is continuous, and it has no zero. If y ∈ ∂B then y is active with u_y = Σ_{j≤N} C_j y_j e_j*,
and f(y) ∈ ker u_y says

  ⟨g(y), Cy⟩ = 0, where Cy = (2y_1, 4y_2, …, 2^N y_N) ≠ 0.

Hence for y ∈ ∂B and 0 ≤ t ≤ 1, ‖(1−t)g(y) + tCy‖_2² = (1−t)²‖g(y)‖_2² + t²‖Cy‖_2² > 0. So g|∂B and C|∂B are homotopic as maps from ∂B to
R^N∖{0}. The map C is a linear isomorphism with positive determinant, so C|∂B has degree 1. But g|∂B extends to the map g: B → R^N∖{0}, so it
has degree 0. Contradiction. ∎

**Remarks.**

1. *Other bases.* If a paracompact Hausdorff space X' contains the Hilbert cube X as a closed subset, set φ = Y off X. This is still l.s.c.,
   and it has no nowhere-zero selection. By contrast, Gutev's Corollary 6.18 gives a nowhere-zero selection for every paracompact C-space and every
   l.s.c. field of infinite-dimensional closed convex sets.
2. *Why the l_1 norm.* The natural first try is φ(y) = y^⊥ on the unit ball of l_2 with the weak topology. The degree argument works, but φ is not
   l.s.c. at 0: small y can have any direction. In the construction above, whenever some l_1-mass escapes to infinity, or ‖u_y‖ = ∞, the
   normalized functionals tend weak* to 0, so the constraint can be dropped at the limit.
3. *Consistency with Theorem B.* The set of active points is an F_σ set, {y : φ(y) = Y} is a dense G_δ set, and φ has no
   l.s.c. subfield of constant finite deficiency, by Theorem B.

---

## Theorem B (constant deficiency, separable Y)

**Theorem B.** Let X be paracompact Hausdorff, Y a separable infinite-dimensional Banach space, k ≥ 0 an integer, and φ an l.s.c. field of closed
linear subspaces of Y of deficiency exactly k. Then φ has a selection without zeros.

This is taken from an earlier, unrefereed note in this repository
(`research/major-open-problems-2026-12-16/topology/michael-nowhere-zero-constant-codimension.md`). It was rechecked line by line and is
rewritten here in full. Write H_x = φ(x). Lower semicontinuity says that x ↦ d(v, H_x) is upper semicontinuous for each v ∈ Y.

**Step 1: charts.** Let k ≥ 1 and let A be a countable dense subset of Y. For a k-dimensional V spanned by elements of A and m ≥ 1, let

  F = F(V,m) = { x : d(v,H_x) ≥ ‖v‖/m for all v ∈ V }.

F is closed. These countably many sets cover X: given x, A has dense image in the k-dimensional space Y/H_x, so some k elements of A have
linearly independent images, and on their span V the seminorm d(·,H_x) is a norm.

Let x ∈ F. Then V ∩ H_x = 0 and dim V = k, so Y = V ⊕ H_x. Let P_x be the projection onto V along H_x. As b − P_x b ∈ H_x,

  ‖P_x b‖ ≤ m d(P_x b, H_x) = m d(b, H_x) ≤ m‖b‖.

For x, x' ∈ F we have P_{x'}P_x b = P_x b, so ‖P_{x'}b − P_x b‖ = ‖P_{x'}(b − P_x b)‖ ≤ m d(b − P_x b, H_{x'}), which tends to 0 as x' → x in F. Let
Q: Y → V be a bounded projection and W = ker Q, an infinite-dimensional separable Banach space. Then J_x = (I − P_x)|_W : W → H_x has inverse
(I − Q)|_{H_x}, ‖J_x‖ ≤ m+1, and (x,w) ↦ J_x w is continuous on F × W. For k = 0 use the single chart F = X, W = Y, J_x = I, Q = 0.

**Step 2: one chart.** Let s be a selection of φ, η: X → (0,∞) continuous and F a chart. *There is a selection s' of φ with ‖s' − s‖ ≤ η on X and
s' ≠ 0 on F.*

Let c = m+1 (c = 1 if k = 0), τ = η/(4c), and b(x) = (I − Q)s(x)/τ(x) ∈ W for x ∈ F. Let D ⊂ W be a dense linear subspace of countable algebraic
dimension. By Baire, D ≠ W, and since D is a linear subspace, there is w ∈ W∖D with ‖w‖ < 1/2. The open sets {x ∈ F : ‖b(x) − d‖ < 1}, d ∈ D, cover the
paracompact space F. A locally finite partition of unity subordinate to them gives a continuous a: F → W with values in D and ‖a − b‖ < 1. Put

  g(x) = τ(x)J_x(a(x) + w), x ∈ F.

Then g(x) ∈ H_x and g is continuous. Since w ∉ D, a(x) + w ≠ 0, so g(x) ≠ 0. As s(x) = τ(x)J_x b(x), ‖g − s‖ ≤ τc·(3/2) < η/2. Define Ψ(x) = {g(x)} for
x ∈ F and Ψ(x) = H_x ∩ {z : ‖z − s(x)‖ ≤ η(x)} for x ∉ F. The values are nonempty, closed and convex.

Ψ is l.s.c. Let z ∈ Ψ(x) ∩ O, O open. If x ∉ F, replace z by a point of the segment [z, s(x)] close to z; so we may assume ‖z − s(x)‖ < η(x). If x ∈ F, then z = g(x)
and this strict inequality holds already. In both cases l.s.c. of H and continuity of s, η give, for x' near x, points of H_{x'} in O at distance < η(x')
from s(x'). For x' ∉ F they lie in Ψ(x') ∩ O. If x ∉ F, nearby points are not in F. If x ∈ F and x' ∈ F is near x, then g(x') ∈ O by continuity.
Michael's convex-valued selection theorem gives a selection s' of Ψ.

**Step 3: all charts.** List the charts as F_1, F_2, …. Let f_0 = 0. Given f_{j−1}, obtain f_j from Step 2 with s = f_{j−1}, F = F_j and

  η_j = 2^{−j−1} min(1, δ_1, …, δ_{j−1}).

Here δ_i: X → (0,1] is continuous with δ_i = min(1,‖f_i‖) on F_i. It exists because f_i ≠ 0 on F_i: extend the continuous function
1/min(1,‖f_i‖) from the closed set F_i to X by Tietze, replace the extension by its maximum with 1, and take the reciprocal. The f_j converge
uniformly to a continuous f, and f(x) ∈ H_x since H_x is closed. If x ∈ F_i then ‖f(x) − f_i(x)‖ ≤ Σ_{j>i} 2^{−j−1}δ_i(x) ≤ ‖f_i(x)‖/2, so f(x) ≠ 0. The F_i cover
X. ∎

---

## Proposition C (a nonseparable case)

**Proposition C.** Let X be a separable metrizable space, Y a nonseparable Hilbert space, and φ an l.s.c. field of closed subspaces of deficiency at
most one. Then φ has a selection without zeros. (The deficiency may vary, so Theorem A fails for nonseparable Hilbert Y with this kind of base.)

*Proof.* For y ∈ Y∖{0} and m ≥ 1 let K = K(y,m) = {x : d(y,φ(x)) ≥ 1/m}, a closed set. For x ∈ K we have φ(x) = ker U_x for a unique U_x ∈ Y* with
U_x(y) = 1, and ‖U_x‖ = 1/d(y,φ(x)) ≤ m. For v ∈ Y the vector v − U_x(v)y lies in φ(x), so for x' ∈ K

  |U_{x'}(v) − U_x(v)| = ‖U_{x'}‖ d(v − U_x(v)y, φ(x')) ≤ m d(v − U_x(v)y, φ(x')) → 0 as x' → x.

So x ↦ U_x(v) is continuous on K. For each rational r the set {x ∈ K : ‖U_x‖ > r} is the union over ‖v‖ ≤ 1 of the relatively open sets {U_x(v) > r}. Since K is
hereditarily Lindelöf, countably many v suffice. So there is a countable D(y,m) in the unit ball of Y with ‖U_x‖ = sup{U_x(v) : v ∈ D(y,m)} for all x ∈ K(y,m).

Closing off in ω steps gives a countable set A ≠ {0}, closed under rational linear combinations, with D(y,m) ⊂ A for all y ∈ A∖{0}, m ≥ 1. Let Y_0 be its
closure, a separable closed subspace. If φ(x) ≠ Y, let u_x be a unit vector orthogonal to φ(x). *Then u_x ∈ Y_0 or u_x ⊥ Y_0.* Indeed, if u_x is
not orthogonal to Y_0, then some y ∈ A∖{0} has ⟨u_x,y⟩ ≠ 0, so x ∈ K(y,m) for some m, and the norm of U_x is a supremum over vectors of the unit ball of Y_0.
So the restriction of U_x to Y_0 has full norm, that is, u_x ∈ Y_0.

Choose unit vectors e_0 ∈ Y_0 and e_1 ⊥ Y_0 (Y is nonseparable). At each x at least one of d(e_0,φ(x)), d(e_1,φ(x)) is 0. The closed sets
B_i = {x : d(e_i,φ(x)) ≥ 1/4} are therefore disjoint. Let λ: X → [0,1] be continuous, 1 on B_0 and 0 on B_1, and f_0 = (1−λ)e_0 + λe_1. Then
‖f_0(x)‖ ≥ 1/√2 and d(f_0(x),φ(x)) ≤ 1/4 everywhere (it is 0 on B_0 ∪ B_1). As in Step 2 above, x ↦ φ(x) ∩ {z : ‖z − f_0(x)‖ ≤ 1/2} is l.s.c. with
nonempty closed convex values. A selection f of it satisfies ‖f‖ ≥ 1/√2 − 1/2 > 0. ∎

---

## Where to look for errors

1. Lower semicontinuity in Theorem A at the points with φ(y) = Y, that is, the case ‖u_n‖ → ∞, and the point that in the case ‖u_n‖ → R < ∞ the limit is
   again active (this is where Σ 1/C_j < ∞ is used).
2. That the boundary condition ⟨g(y), Cy⟩ = 0 is exact: it uses that u_y involves only e_1*, …, e_N* for y ∈ ∂B, not that f(y) lies in the span of e_1, …, e_N.
3. The reading of "finite deficiency": the deficiency may depend on x. If one insists on deficiency ≥ 1, use the Corollary.

`check.py` in this folder tests the formulas numerically for Y = l_2. It is a sanity check, not part of the proof.

---

## Remarks added after the review, including a priority question

An independent AI referee rederived every step and found no mathematical error ([report](../michael-review/REPORT.md)):
Theorem A, its Corollary, the extension to every separable Y, Theorem B and Proposition C are all judged **correct**. The
coordinating session also rederived Theorem A (both halves) and found no error. This is not human peer review. The
following is part of this document.

**Exactly what is answered.** Read the verdict as: **finite deficiency, allowed to vary with x: NO** (Theorem A). The
printed question says "each φ(x) a linear subspace of deficiency one (or of finite deficiency)"; read literally this lets
the deficiency depend on x, and Theorem A answers that parenthetical clause. It does **not** touch the main clause
(deficiency one) or any fixed finite deficiency: for one fixed finite deficiency and separable Y the answer is YES
(Theorem B), which goes against Michael's conjecture of a negative answer; for nonseparable Y the deficiency-one clause
is **open**.

**Context in Michael's chapter.** Remark 3.6 there gives nowhere-zero selections when dim X < ∞, and Gutev's Corollary
6.18 does so for paracompact C-spaces, so no finite-dimensional base can give a counterexample (the obvious attempt,
φ(x) = x^⊥ on the sphere of a finite-dimensional ball and Y inside, has the constant selection e_{N+1}). Remark 3.7 there
records that nowhere-zero selections were already known to fail for fields of **infinite-dimensional** closed subspaces
(Dranishnikov 1988; Toruńczyk–West), and lists finite deficiency as open. What Theorem A adds is finite deficiency.

**A printed sentence that must be resolved before novelty is claimed.** D. Repovš and P. V. Semenov, *Continuous
Selections of Multivalued Mappings* (Kluwer, 1998), p. 208, say: "Michael posed a problem in [275] of 0-avoiding
selection of a lower semicontinuous mapping F: X → Y with values being finite codimension subspaces of Y. Dranišnikov
[105] gave a counterexample (see Applications, §5.5)." Here [105] is A. N. Dranishnikov, *A fibration that does not
accept two disjoint many-valued sections*, Topology Appl. 35 (1990), 71–73. Taken literally this is prior art for
Theorem A. The referee believes it is a misstatement ("infinite-dimensional" became "finite codimension"), because:
§5.5 of the book contains only a theorem on disjoint selections, with no finite-codimension subspaces; Michael's Remark
3.7 credits Dranishnikov's example only with the infinite-dimensional case and lists finite deficiency as open in the
same chapter; Gutev (2020) cites both Dranishnikov papers and still lists the question as open; the zbMATH review of
[105] (Zbl 0715.54006) mentions no linear subspaces; and for a fixed finite codimension and separable Y the printed
claim would contradict Theorem B. **Neither the referee nor the coordinating session could read [105]** (the
publisher's page refused access). Someone with library access should read its three pages. Until then this result is
"correct, novelty unconfirmed". The lines "No earlier solution found" and "Not read: Repovš–Semenov's book" in
STATUS.md are superseded by this paragraph.

**Not checked by the referee:** the originals of Dranishnikov 1988 and 1990, Toruńczyk–West 1989 and Michael 1988;
Dobrowolski–van Mill; the 2002 Repovš–Semenov survey; MathSciNet; the proofs of the cited standard theorems (Michael's
selection theorem, Markushevich bases) and of Gutev's Corollary 6.18; the sketches in STATUS.md. Theorem B was not found
in print either, but its proof uses only standard tools, so a specialist should be asked.
