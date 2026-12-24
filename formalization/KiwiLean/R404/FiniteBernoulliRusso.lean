import KiwiLean.R404.FiniteBernoulliHarris
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Margulis–Russo for finite increasing Boolean events. Pair each
configuration with the one obtained by flipping the differentiated bit. -/

open Set Function
open scoped Classical BigOperators
noncomputable section

namespace KiwiLean.R404

variable {α : Type*} [Fintype α]

def flipAt (i : α) (a : α → Bool) : α → Bool := Function.update a i (!a i)

omit [Fintype α] in
theorem flipAt_involutive (i : α) : Function.Involutive (flipAt i) := by
  intro a
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, Function.update_of_ne h]

def flipEquiv (i : α) : (α → Bool) ≃ (α → Bool) :=
  (flipAt_involutive i).toPerm _

def pivotal (S : Set (α → Bool)) (i : α) : Set (α → Bool) :=
  {a | ¬ (a ∈ S ↔ flipAt i a ∈ S)}

def omitWeight (p : ℝ) (i : α) (a : α → Bool) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, boolWeight p (a j)

def bitDeriv (b : Bool) : ℝ := if b then 1 else -1

theorem hasDerivAt_colorWeight (a : α → Bool) (p : ℝ) :
    HasDerivAt (fun q ↦ colorWeight q a) (∑ i, omitWeight p i a * bitDeriv (a i)) p := by
  unfold colorWeight omitWeight
  simpa only [smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset α))
      (f := fun i q ↦ boolWeight q (a i)) (f' := fun i ↦ bitDeriv (a i)) (x := p) (by
        intro i _
        cases h : a i
        · simpa [h,boolWeight,bitDeriv] using (hasDerivAt_id' p).const_sub (1 : ℝ)
        · simpa [h,boolWeight,bitDeriv] using hasDerivAt_id' p))

theorem omitWeight_flip (p : ℝ) (i : α) (a : α → Bool) :
    omitWeight p i (flipAt i a) = omitWeight p i a := by
  apply Finset.prod_congr rfl
  intro j hj
  rw [flipAt, Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem colorWeight_factor (p : ℝ) (i : α) (a : α → Bool) :
    colorWeight p a = boolWeight p (a i) * omitWeight p i a := by
  unfold colorWeight omitWeight
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem russo_pair (S : Set (α → Bool)) (hS : IncreasingColors S)
    (p : ℝ) (i : α) (a : α → Bool) :
    (if a ∈ S then omitWeight p i a * bitDeriv (a i) else 0) +
      (if flipAt i a ∈ S then omitWeight p i (flipAt i a) * bitDeriv (flipAt i a i) else 0) =
    (if a ∈ pivotal S i then colorWeight p a else 0) +
      (if flipAt i a ∈ pivotal S i then colorWeight p (flipAt i a) else 0) := by
  have inv := flipAt_involutive i a
  have same : flipAt i a ∈ pivotal S i ↔ a ∈ pivotal S i := by
    change (¬ (flipAt i a ∈ S ↔ flipAt i (flipAt i a) ∈ S)) ↔ _
    rw [inv]
    exact not_congr iff_comm
  have bit : flipAt i a i = !a i := by simp [flipAt]
  have mono₁ (h : a i = true) : colorBelow a (flipAt i a) := by
    intro j hj
    by_cases q : j = i
    · simpa [q] using h
    · simpa [flipAt,Function.update_of_ne q] using hj
  have mono₀ (h : a i = false) : colorBelow (flipAt i a) a := by
    intro j hj
    by_cases q : j = i
    · simp [q,bit,h]
    · simpa [flipAt,Function.update_of_ne q] using hj
  rw [same, omitWeight_flip, colorWeight_factor p i a, colorWeight_factor p i (flipAt i a),
    omitWeight_flip, bit]
  by_cases ha : a ∈ S <;> by_cases hb : flipAt i a ∈ S <;> cases h : a i
  all_goals
    try solve | exact (hb (hS ha (mono₀ h))).elim | exact (ha (hS hb (mono₁ h))).elim
  all_goals simp [ha,hb,pivotal,boolWeight,bitDeriv]
  all_goals ring

theorem hasDerivAt_eventWeight_russo (S : Set (α → Bool)) (hS : IncreasingColors S) (p : ℝ) :
    HasDerivAt (fun q ↦ eventWeight (colorWeight q) S)
      (∑ i, eventWeight (colorWeight p) (pivotal S i)) p := by
  have deriv := HasDerivAt.fun_sum (u := (Finset.univ : Finset (α → Bool)))
    (A := fun a q ↦ if a ∈ S then colorWeight q a else 0)
    (A' := fun a ↦ if a ∈ S then (∑ i, omitWeight p i a * bitDeriv (a i)) else 0) (x := p)
    (by
      intro a _
      by_cases h : a ∈ S
      · simpa only [ite_eq_left h] using hasDerivAt_colorWeight a p
      · simpa only [ite_eq_right h] using hasDerivAt_const p (0 : ℝ))
  have eq :
      (∑ a : α → Bool, if a ∈ S then (∑ i, omitWeight p i a * bitDeriv (a i)) else 0) =
        ∑ i, eventWeight (colorWeight p) (pivotal S i) := by
    have split (a : α → Bool) :
        (if a ∈ S then (∑ i, omitWeight p i a * bitDeriv (a i)) else 0) =
          ∑ i, if a ∈ S then omitWeight p i a * bitDeriv (a i) else 0 := by
      by_cases h : a ∈ S <;> simp [h]
    simp_rw [split]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    let F (a : α → Bool) := if a ∈ S then omitWeight p i a * bitDeriv (a i) else 0
    let G (a : α → Bool) := if a ∈ pivotal S i then colorWeight p a else 0
    change ∑ a, F a = ∑ a, G a
    have eF : ∑ a, F (flipAt i a) = ∑ a, F a := (flipEquiv i).sum_comp F
    have eG : ∑ a, G (flipAt i a) = ∑ a, G a := (flipEquiv i).sum_comp G
    have e := Finset.sum_congr (s₁ := (Finset.univ : Finset (α → Bool))) rfl
      (fun a _ ↦ russo_pair S hS p i a)
    change ∑ a, (F a + F (flipAt i a)) = ∑ a, (G a + G (flipAt i a)) at e
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,eF,eG] at e
    linarith
  rw [← eq]
  exact deriv

open MeasureTheory

theorem finiteColorLaw_real_as_weight (p : Set.Icc (0 : ℝ) 1) (S : Set (α → Bool)) :
    (finiteColorLaw p).real S = eventWeight (colorWeight (p : ℝ)) S := by
  let h := colorWeight_nonneg (α := α) p.property.1 p.property.2
  rw [measureReal_def, finiteColorLaw_eq_atomic, atomicWeightMeasure_apply _ h,
    ENNReal.toReal_ofReal (eventWeight_nonneg h S)]

theorem finiteColorLaw_diff_russo (S : Set (α → Bool)) (hS : IncreasingColors S)
    (u v : Set.Icc (0 : ℝ) 1) (uv : (u : ℝ) < (v : ℝ)) :
    ∃ p : Set.Icc (0 : ℝ) 1, (p : ℝ) ∈ Set.Ioo (u : ℝ) (v : ℝ) ∧
      (finiteColorLaw v).real S - (finiteColorLaw u).real S =
        ((v : ℝ) - (u : ℝ)) * ∑ i, (finiteColorLaw p).real (pivotal S i) := by
  let F (r : ℝ) := eventWeight (colorWeight r) S
  have d (r : ℝ) := hasDerivAt_eventWeight_russo S hS r
  have diff : Differentiable ℝ F := fun r ↦ (d r).differentiableAt
  obtain ⟨r, hr, h⟩ := exists_deriv_eq_slope F uv diff.continuous.continuousOn diff.differentiableOn
  let p : Set.Icc (0 : ℝ) 1 := ⟨r, u.property.1.trans hr.1.le, hr.2.le.trans v.property.2⟩
  refine ⟨p, hr, ?_⟩
  simp_rw [finiteColorLaw_real_as_weight]
  rw [(d r).deriv] at h
  change F v - F u = _
  rw [eq_div_iff (sub_ne_zero.mpr uv.ne')] at h
  simpa only [mul_comm] using h.symm

#print axioms finiteColorLaw_diff_russo

end KiwiLean.R404
