module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Tactic

@[expose] public section

/-!
# R401 §6: Newton interpolation on the actual projective Cartesian chart

At the affine exponent vector a use the projective point (1,a).
For each retained exponent b and degree r≥|b| use the degree-r
Newton form obtained by homogenizing the products of (u_i-j).
It evaluates to zero unless b≤a coordinatewise and to a nonzero
diagonal value at a=b. The independent retained forms give the
lower rank inequality, already on the actual homogeneous evaluation
map. A separate spanning argument proves the reverse inequality
using downward closure of the set.
-/

namespace KiwiLean.R401.CartesianNewton

open scoped BigOperators
open Module MvPolynomial

noncomputable section

variable {K σ : Type*} [Field K] [Fintype σ]

abbrev Exponent (σ : Type*) := σ →₀ ℕ

/-- The projective point in the y=1 chart with the given integral
affine coordinates. -/
def point (K : Type*) [Field K] (a : Exponent σ) : Option σ → K :=
  fun o => o.elim 1 (fun i => (a i : K))

/-- The unpadded homogeneous Newton form, one factor for each
integer coordinate step strictly below the given exponent. -/
def newtonBase (K : Type*) [Field K] (b : Exponent σ) : MvPolynomial (Option σ) K :=
  ∏ i, ∏ a ∈ Finset.range (b i), (X (some i) - C (a : K) * X none)

/-- The degree-r homogeneous Newton form using the chart coordinate y
to supply the missing degree. -/
def newtonForm (K : Type*) [Field K] (r : ℕ) (b : Exponent σ) : MvPolynomial (Option σ) K :=
  X none ^ (r-b.degree) * newtonBase K b

theorem newtonBase_homogeneous (b : Exponent σ) : (newtonBase K b).IsHomogeneous b.degree := by
  rw [newtonBase,Finsupp.degree_eq_sum]
  apply IsHomogeneous.prod
  intro i _
  have factors := IsHomogeneous.prod (Finset.range (b i))
    (fun a => X (some i) - C (a : K) * X (none : Option σ)) (fun _ => 1)
    (fun a _ => (isHomogeneous_X _ _).sub (isHomogeneous_C_mul_X _ _))
  simpa only [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one] using factors

theorem newtonForm_homogeneous (r : ℕ) (b : Exponent σ) (inside : b.degree ≤ r) :
    (newtonForm K r b).IsHomogeneous r := by
  have product := (isHomogeneous_X_pow (R:=K) (none : Option σ) (r-b.degree)).mul
    (newtonBase_homogeneous (K:=K) b)
  rwa [Nat.sub_add_cancel inside] at product

/-- Every evaluation is the product of the coordinate falling
factorials; the homogenizing coordinate evaluates to 1. -/
theorem eval_newtonForm (r : ℕ) (a b : Exponent σ) :
    MvPolynomial.eval (point K a) (newtonForm K r b) =
      ∏ i, ∏ j ∈ Finset.range (b i), ((a i : K) - (j : K)) := by
  simp [newtonForm,newtonBase,point,map_prod]

theorem eval_newtonForm_zero_of_not_le (r : ℕ) (a b : Exponent σ)
    (notLe : ¬ ∀ i, b i ≤ a i) :
    MvPolynomial.eval (point K a) (newtonForm K r b) = 0 := by
  classical
  push Not at notLe
  obtain ⟨i,lt⟩ := notLe
  rw [eval_newtonForm]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (Finset.prod_eq_zero (Finset.mem_range.mpr lt) (sub_self _))

/-- The triangular diagonal is nonzero with exactly the source's
nonzero-small-integer condition. -/
theorem eval_newtonForm_self_ne_zero {d : ℕ}
    (good : ∀ a, 0<a → a≤d → (a : K) ≠ 0)
    (r : ℕ) (a : Exponent σ) (within : a.degree ≤ d) :
    MvPolynomial.eval (point K a) (newtonForm K r a) ≠ 0 := by
  rw [eval_newtonForm]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have lt := Finset.mem_range.mp hj
  have ai : a i ≤ a.degree := by
    rw [Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [← Nat.cast_sub lt.le]
  exact good (a i-j) (Nat.sub_pos_of_lt lt) ((Nat.sub_le _ _).trans (ai.trans within))

theorem degree_lt_of_pointwise_le_of_ne {a b : Exponent σ} (ab : ∀ i, a i ≤ b i)
    (different : a ≠ b) : a.degree < b.degree := by
  classical
  have diff : ∃ i, a i ≠ b i := by
    by_contra! h
    exact different (Finsupp.ext h)
  obtain ⟨i,hi⟩ := diff
  rw [Finsupp.degree_eq_sum,Finsupp.degree_eq_sum]
  exact Finset.sum_lt_sum (fun i _ => ab i) ⟨i,Finset.mem_univ i,lt_of_le_of_ne (ab i) hi⟩

/-- The points retained through degree r. -/
def low (U : Finset (Exponent σ)) (r : ℕ) : Finset (Exponent σ) :=
  U.filter (fun a => a.degree ≤ r)

/-- Evaluate forms on the actual projective points. -/
def evaluation (K : Type*) [Field K] (U : Finset (Exponent σ)) :
    MvPolynomial (Option σ) K →ₗ[K] (U → K) :=
  LinearMap.pi fun a => (MvPolynomial.aeval (point K a.val)).toLinearMap

omit [Fintype σ] in
@[simp] theorem evaluation_apply (U : Finset (Exponent σ)) (p : MvPolynomial (Option σ) K) (a : U) :
    evaluation K U p a = MvPolynomial.eval (point K a.val) p := rfl

/-- The vector of all chart evaluations of a retained Newton form. -/
def newtonValues (K : Type*) [Field K] (U : Finset (Exponent σ)) (r : ℕ) (b : low U r) :
    U → K := evaluation K U (newtonForm K r b.val)

/-- The original degree-r forms give this actual evaluation range. -/
def evaluationPiece (K : Type*) [Field K] (U : Finset (Exponent σ)) (r : ℕ) :
    Submodule K (U → K) :=
  (homogeneousSubmodule (Option σ) K r).map (evaluation K U)

theorem newtonValues_mem_evaluationPiece (U : Finset (Exponent σ)) (r : ℕ) (b : low U r) :
    newtonValues K U r b ∈ evaluationPiece K U r :=
  ⟨newtonForm K r b.val,newtonForm_homogeneous r b.val (Finset.mem_filter.mp b.property).2,rfl⟩

/-- In a purported dependence, evaluate at the point a. Terms b≰a
vanish. Terms b<a have smaller total degree and their coefficients
already vanish. The remaining term is the nonzero diagonal. -/
theorem newtonValues_linearIndependent {d : ℕ}
    (good : ∀ a, 0<a → a≤d → (a : K) ≠ 0)
    (U : Finset (Exponent σ)) (r : ℕ) (rD : r ≤ d) :
    LinearIndependent K (newtonValues K U r) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c relation a
  have induct (n : ℕ) : ∀ a : low U r, a.val.degree = n → c a = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ha
      let pt : U := ⟨a.val,(Finset.mem_filter.mp a.property).1⟩
      have relationAt : (∑ b : low U r, c b *
          MvPolynomial.eval (point K a.val) (newtonForm K r b.val)) = 0 := by
        simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
          newtonValues,evaluation_apply,pt] using congrFun relation pt
      rw [Finset.sum_eq_single a] at relationAt
      · exact (mul_eq_zero.mp relationAt).resolve_right
          (eval_newtonForm_self_ne_zero good r a.val ((Finset.mem_filter.mp a.property).2.trans rD))
      · intro b _ diff
        by_cases pointwise : ∀ i, b.val i ≤ a.val i
        · have degreeLt := degree_lt_of_pointwise_le_of_ne pointwise
            (fun eq => diff (Subtype.ext eq))
          rw [ih _ (degreeLt.trans_eq ha) b rfl,zero_mul]
        · rw [eval_newtonForm_zero_of_not_le r a.val b.val pointwise,mul_zero]
      · simp
  exact induct a.val.degree a rfl

theorem low_card_le_eval_rank {d : ℕ}
    (good : ∀ a, 0<a → a≤d → (a : K) ≠ 0)
    (U : Finset (Exponent σ)) (r : ℕ) (rD : r ≤ d) :
    (low U r).card ≤ finrank K (evaluationPiece K U r) := by
  classical
  let f : low U r → evaluationPiece K U r :=
    fun b => ⟨newtonValues K U r b,newtonValues_mem_evaluationPiece U r b⟩
  have independent : LinearIndependent K f := by
    apply LinearIndependent.of_comp (evaluationPiece K U r).subtype
    exact newtonValues_linearIndependent good U r rD
  simpa only [Fintype.card_coe] using independent.fintype_card_le_finrank

end

end KiwiLean.R401.CartesianNewton
