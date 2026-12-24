module

public import KiwiLean.R401.CartesianNewton

@[expose] public section

/-!
# R401 §6: exact Cartesian evaluation rank

Multiplying a Newton row by one chart coordinate replaces it by the
next Newton row plus the old row times the current integer. New
indices outside the finite order ideal contribute exactly zero.
Induction on actual monomials therefore puts the whole homogeneous
evaluation range in the span of the retained low Newton rows. Their
checked triangular independence then gives the precise rank formula.
-/

namespace KiwiLean.R401.CartesianNewtonRank

open scoped BigOperators
open Module MvPolynomial
open CartesianNewton

noncomputable section

variable {K σ : Type*} [Field K] [Fintype σ]

/-- The exact downward condition for the finite Cartesian point set. -/
def DownwardClosed (U : Finset (Exponent σ)) : Prop :=
  ∀ a ∈ U, ∀ b : Exponent σ, (∀ i, b i ≤ a i) → b ∈ U

/-- The value row depends only on the exponent and not on how many
homogenizing y factors supplied the remaining degree. -/
def newtonRow (K : Type*) [Field K] (U : Finset (Exponent σ)) (b : Exponent σ) : U → K :=
  fun a => ∏ i, ∏ j ∈ Finset.range (b i), ((a.val i : K) - (j : K))

theorem newtonValues_eq_row (U : Finset (Exponent σ)) (r : ℕ) (b : low U r) :
    newtonValues K U r b = newtonRow K U b.val := by
  ext a
  exact eval_newtonForm r a.val b.val

/-- The linear action on value vectors of multiplying by one
homogeneous coordinate (including y, the constant one on the chart). -/
def coordinateMul (K : Type*) [Field K] (U : Finset (Exponent σ)) (i : Option σ) :
    (U → K) →ₗ[K] (U → K) where
  toFun v a := point K a.val i * v a
  map_add' u v := by
    ext a
    exact mul_add _ _ _
  map_smul' c v := by
    ext a
    change point K a.val i * (c*v a) = c*(point K a.val i*v a)
    ring

omit [Fintype σ] in
theorem evaluation_mul_X (U : Finset (Exponent σ)) (p : MvPolynomial (Option σ) K) (i : Option σ) :
    evaluation K U (p * X i) = coordinateMul K U i (evaluation K U p) := by
  ext a
  change MvPolynomial.eval (point K a.val) (p * X i) =
    point K a.val i * MvPolynomial.eval (point K a.val) p
  rw [map_mul,eval_X,mul_comm]

/-- The decisive falling-factorial identity at all Cartesian points:
u_i N_b = N_(b+e_i) + b_i N_b. -/
theorem coordinateMul_newtonRow (U : Finset (Exponent σ)) (b : Exponent σ) (i : σ) :
    coordinateMul K U (some i) (newtonRow K U b) =
      newtonRow K U (b+Finsupp.single i 1) + (b i : K) • newtonRow K U b := by
  classical
  ext a
  let value : K := (a.val i : K)-(b i : K)
  let row (j : σ) : K := ∏ k ∈ Finset.range (b j), ((a.val j : K)-(k : K))
  have oneCoordinate (j : σ) :
      (∏ k ∈ Finset.range ((b+Finsupp.single i 1 : Exponent σ) j), ((a.val j : K)-(k : K))) =
        row j * (if j=i then value else 1) := by
    by_cases h : j=i
    · subst j
      rw [Finsupp.add_apply,Finsupp.single_eq_same,Finset.prod_range_succ,ite_eq_left rfl]
    · rw [Finsupp.add_apply,Finsupp.single_eq_of_ne h,add_zero,ite_eq_right h,mul_one]
  have factor : (∏ j, if j=i then value else 1) = value := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ h; simp [h]
    · simp
  have grow : newtonRow K U (b+Finsupp.single i 1) a = newtonRow K U b a * value := by
    change (∏ j, ∏ k ∈ Finset.range ((b+Finsupp.single i 1 : Exponent σ) j), ((a.val j : K)-(k : K))) =
      (∏ j, row j) * value
    rw [← factor,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => oneCoordinate j)
  change (a.val i : K)*newtonRow K U b a =
    newtonRow K U (b+Finsupp.single i 1) a + (b i : K)*newtonRow K U b a
  rw [grow]
  dsimp [value]
  ring

/-- The span of the evaluations with retained exponents of degree ≤ r. -/
def newtonSpan (K : Type*) [Field K] (U : Finset (Exponent σ)) (r : ℕ) :
    Submodule K (U → K) :=
  Submodule.span K (Set.range (newtonValues K U r))

theorem newtonRow_zero_of_not_mem (U : Finset (Exponent σ)) (closed : DownwardClosed U)
    (b : Exponent σ) (out : b ∉ U) : newtonRow K U b = 0 := by
  ext a
  have notLe : ¬ ∀ i, b i ≤ a.val i := fun le => out (closed a.val a.property b le)
  change (∏ i, ∏ j ∈ Finset.range (b i), ((a.val i : K)-(j : K))) = 0
  rw [← eval_newtonForm 0 a.val b]
  exact eval_newtonForm_zero_of_not_le 0 a.val b notLe

theorem newtonRow_mem_span (U : Finset (Exponent σ)) (closed : DownwardClosed U)
    (r : ℕ) (b : Exponent σ) (inside : b.degree ≤ r) :
    newtonRow K U b ∈ newtonSpan K U r := by
  classical
  by_cases inU : b ∈ U
  · apply Submodule.subset_span
    refine ⟨⟨b,Finset.mem_filter.mpr ⟨inU,inside⟩⟩,?_⟩
    exact newtonValues_eq_row U r _
  · rw [newtonRow_zero_of_not_mem U closed b inU]
    exact Submodule.zero_mem _

theorem newtonSpan_mono (U : Finset (Exponent σ)) {r s : ℕ} (rs : r ≤ s) :
    newtonSpan K U r ≤ newtonSpan K U s := by
  apply Submodule.span_mono
  rintro _ ⟨b,rfl⟩
  let b' : low U s := ⟨b.val,Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp b.property).1, (Finset.mem_filter.mp b.property).2.trans rs⟩⟩
  exact ⟨b',(newtonValues_eq_row U s b').trans (newtonValues_eq_row U r b).symm⟩

theorem coordinateMul_mem_span_next (U : Finset (Exponent σ)) (closed : DownwardClosed U)
    (r : ℕ) (i : Option σ) {z : U → K} (inSpan : z ∈ newtonSpan K U r) :
    coordinateMul K U i z ∈ newtonSpan K U (r+1) := by
  cases i with
  | none =>
    have id : coordinateMul K U none z = z := by ext a; exact one_mul _
    rw [id]
    exact newtonSpan_mono U (Nat.le_succ r) inSpan
  | some i =>
    have bound : newtonSpan K U r ≤ (newtonSpan K U (r+1)).comap (coordinateMul K U (some i)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b,rfl⟩
      have inDegree : b.val.degree ≤ r := (Finset.mem_filter.mp b.property).2
      change coordinateMul K U (some i) (newtonValues K U r b) ∈ newtonSpan K U (r+1)
      rw [newtonValues_eq_row,coordinateMul_newtonRow]
      apply Submodule.add_mem
      · apply newtonRow_mem_span U closed
        rw [map_add,Finsupp.degree_single]
        exact Nat.add_le_add_right inDegree 1
      · apply Submodule.smul_mem
        exact newtonRow_mem_span U closed (r+1) b.val (inDegree.trans (Nat.le_succ r))
    exact bound inSpan

private theorem evaluate_mul_pow_mem_span (U : Finset (Exponent σ)) (closed : DownwardClosed U)
    (p : MvPolynomial (Option σ) K) (r : ℕ) (contains : evaluation K U p ∈ newtonSpan K U r)
    (i : Option σ) (a : ℕ) :
    evaluation K U (p*X i ^ a) ∈ newtonSpan K U (r+a) := by
  induction a with
  | zero => simpa using contains
  | succ a ih =>
    rw [pow_succ,← mul_assoc,evaluation_mul_X]
    exact coordinateMul_mem_span_next U closed (r+a) i ih

/-- The bound on the span for a genuine degree-|b| monomial, obtained
without assuming an interpolating basis. -/
theorem evaluate_monomial_mem_span (U : Finset (Exponent σ)) (closed : DownwardClosed U)
    (b : Exponent (Option σ)) (c : K) :
    evaluation K U (monomial b c) ∈ newtonSpan K U b.degree := by
  classical
  induction b using Finsupp.induction with
  | zero =>
    rw [map_zero]
    have value : evaluation K U (monomial 0 c) = c • newtonRow K U (0 : Exponent σ) := by
      ext a
      simp [evaluation_apply,newtonRow]
    rw [value]
    exact Submodule.smul_mem _ c (newtonRow_mem_span U closed 0 0 (by simp))
  | single_add i a b _ _ ih =>
    rw [monomial_single_add,map_add,Finsupp.degree_single,mul_comm,add_comm a]
    exact evaluate_mul_pow_mem_span U closed _ b.degree ih i a

/-- Every homogeneous form evaluates into the span of the retained
Newton rows of no greater degree. -/
theorem evaluationPiece_eq_newtonSpan (U : Finset (Exponent σ)) (closed : DownwardClosed U) (r : ℕ) :
    evaluationPiece K U r = newtonSpan K U r := by
  classical
  apply le_antisymm
  · rintro _ ⟨p,hom,rfl⟩
    have evalSum : evaluation K U p =
        ∑ b ∈ p.support, evaluation K U (monomial b (p.coeff b)) := by
      conv_lhs => rw [p.as_sum]
      rw [map_sum]
    rw [evalSum]
    apply Submodule.sum_mem
    intro b hb
    have degree : b.degree = r := by
      by_contra h
      exact (MvPolynomial.mem_support_iff.mp hb) (IsHomogeneous.coeff_eq_zero hom h)
    rw [← degree]
    exact evaluate_monomial_mem_span U closed b (p.coeff b)
  · apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    exact newtonValues_mem_evaluationPiece U r b

/-- The exact homogeneous evaluation rank of the finite Cartesian set.
Normalization is in the projective chart, not a monomial support count
on an unrelated vector space. -/
theorem evaluation_rank_eq_low_card {d : ℕ}
    (good : ∀ a, 0<a → a≤d → (a : K) ≠ 0)
    (U : Finset (Exponent σ)) (closed : DownwardClosed U) (r : ℕ) (rD : r ≤ d) :
    finrank K (evaluationPiece K U r) = (low U r).card := by
  rw [evaluationPiece_eq_newtonSpan U closed r, newtonSpan, ← Fintype.card_coe (low U r)]
  apply finrank_span_eq_card
  exact newtonValues_linearIndependent good U r rD

/-- The whole point space is reached once r is at least the maximum
degree in the finite exponent set. -/
theorem evaluationPiece_top {d : ℕ}
    (good : ∀ a, 0<a → a≤d → (a : K) ≠ 0)
    (U : Finset (Exponent σ)) (closed : DownwardClosed U) (r : ℕ) (rD : r ≤ d)
    (allLow : ∀ a ∈ U, a.degree ≤ r) :
    evaluationPiece K U r = ⊤ := by
  classical
  have lowAll : low U r = U := Finset.filter_true_of_mem allLow
  apply Submodule.eq_top_of_finrank_eq
  rw [evaluation_rank_eq_low_card good U closed r rD,lowAll,Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

end

end KiwiLean.R401.CartesianNewtonRank
