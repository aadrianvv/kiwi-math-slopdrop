module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Uniform finite probability masses for old PMF clients

Mathlib now has a uniform *measure* on a finset. These two constructors
keep the original discrete PMF interface, even on a type without a
chosen measurable space. Each supported atom gets weight `1 / card`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace PMF

variable {α : Type*}

/-- The finite probability mass with uniform weights on a nonempty finite set. -/
noncomputable def lrrUniformOfFinset (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  let w (x : α) : ℝ≥0∞ := if x ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0
  refine PMF.ofFinset w s ?_ (fun x hx => by simp [w, hx])
  calc
    (∑ x ∈ s, w x) = ∑ _ ∈ s, (s.card : ℝ≥0∞)⁻¹ :=
      Finset.sum_congr rfl (fun x hx => ite_eq_left hx)
    _ = (s.card : ℝ≥0∞) * (s.card : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_ne_zero) (ENNReal.natCast_ne_top _)

open scoped Classical in
@[simp] theorem lrrUniformOfFinset_apply (s : Finset α) (hs : s.Nonempty) (x : α) :
    lrrUniformOfFinset s hs x = if x ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 :=
  rfl

theorem lrrUniformOfFinset_apply_of_mem {s : Finset α} (hs : s.Nonempty)
    {x : α} (hx : x ∈ s) :
    lrrUniformOfFinset s hs x = (s.card : ℝ≥0∞)⁻¹ := by
  simp [hx]

noncomputable def lrrUniformOfFintype (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  lrrUniformOfFinset Finset.univ Finset.univ_nonempty

@[simp] theorem lrrUniformOfFintype_apply [Fintype α] [Nonempty α] (x : α) :
    lrrUniformOfFintype α x = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  simp [lrrUniformOfFintype]

open scoped Classical in
@[simp] theorem toOuterMeasure_lrrUniformOfFinset_apply {s : Finset α} (hs : s.Nonempty)
    (t : Set α) :
    (lrrUniformOfFinset s hs).toOuterMeasure t = ((s.filter (· ∈ t)).card : ℝ≥0∞) / s.card := by
  classical
  let u := s.filter (· ∈ t)
  let p := lrrUniformOfFinset s hs
  have outside (a : α) (ha : a ∉ u) : t.indicator p a = 0 := by
    by_cases h : a ∈ t
    · have notS : a ∉ s := fun j => ha (Finset.mem_filter.mpr ⟨j, h⟩)
      simp [p, h, notS]
    · simp [h]
  have inside (a : α) (ha : a ∈ u) : t.indicator p a = (s.card : ℝ≥0∞)⁻¹ := by
    obtain ⟨hs', ht'⟩ := Finset.mem_filter.mp ha
    simp [p, hs', ht']
  change p.toOuterMeasure t = (u.card : ℝ≥0∞) / s.card
  rw [PMF.toOuterMeasure_apply, tsum_eq_sum (s := u) outside]
  calc
    _ = ∑ _ ∈ u, (s.card : ℝ≥0∞)⁻¹ := Finset.sum_congr rfl inside
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem toOuterMeasure_lrrUniformOfFintype_apply [Fintype α] [Nonempty α]
    (t : Set α) [Fintype t] :
    (lrrUniformOfFintype α).toOuterMeasure t = (Fintype.card t : ℝ≥0∞) / Fintype.card α := by
  classical
  rw [lrrUniformOfFintype, toOuterMeasure_lrrUniformOfFinset_apply, Fintype.card_subtype,
    Finset.card_univ]

end PMF
