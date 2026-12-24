import Mathlib.Probability.IdentDistrib
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Independent pools of stopped pieces. The trial sets need not be
disjoint or independent on a single piece. They will be tested in
strictly separated groups, after a whole untouched reserve group. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory ProbabilityTheory Set Real
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {X : ℕ → Ω → E} {s k : ℕ} {a b : ℝ} {U V : Set E}

structure Pieces (μ : Measure Ω) (X : ℕ → Ω → E) : Prop where
  meas : ∀ i, Measurable (X i)
  indep : iIndepFun X μ
  same : ∀ i, IdentDistrib (X i) (X 0) μ μ

def gather (X : ℕ → Ω → E) (s k : ℕ) (ω : Ω) (i : Fin k) := X (s+i.val) ω

def pool (k : ℕ) (U : Set E) := {w : Fin k → E | ∃ i, w i ∈ U}

def trial (X : ℕ → Ω → E) (s k : ℕ) (U : Set E) := gather X s k ⁻¹' pool k U

def bonus (X : ℕ → Ω → E) (k : ℕ) (U V : Set E) :=
  trial X k k U ∩ trial X (2*k) k V

def gain (a b : ℝ) := (1-exp (-a))*(1-exp (-b))

theorem gain_bounds (ha : 0 < a) (hb : 0 < b) : 0 < gain a b ∧ gain a b ≤ 1 := by
  have hx : 0 < 1-exp (-a) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hy : 0 < 1-exp (-b) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  exact ⟨mul_pos hx hy, (mul_le_of_le_one_left hy.le (sub_le_self _ (exp_pos _).le)).trans
    (sub_le_self _ (exp_pos _).le)⟩

theorem pool_meas (k : ℕ) (hU : MeasurableSet U) : MeasurableSet (pool k U) := by
  have he : pool k U = ⋃ i : Fin k, (fun w : Fin k → E ↦ w i) ⁻¹' U := by
    ext w
    simp [pool]
  rw [he]
  exact MeasurableSet.iUnion fun i ↦ hU.preimage (measurable_pi_apply i)

namespace Pieces

theorem gather_meas (P : Pieces μ X) (s k : ℕ) : Measurable (gather X s k) :=
  Measurable.of_eval fun i ↦ P.meas (s+i.val)

theorem trial_meas (P : Pieces μ X) (s k : ℕ) (hU : MeasurableSet U) :
    MeasurableSet (trial X s k U) :=
  (pool_meas k hU).preimage (P.gather_meas s k)

theorem bonus_meas (P : Pieces μ X) (k : ℕ) (hU : MeasurableSet U)
    (hV : MeasurableSet V) : MeasurableSet (bonus X k U V) :=
  (P.trial_meas k k hU).inter (P.trial_meas (2*k) k hV)

theorem gather_indep (P : Pieces μ X) (s k : ℕ) :
    iIndepFun (fun i : Fin k ↦ X (s+i.val)) μ :=
  P.indep.precomp (g := fun i : Fin k ↦ s+i.val)
    (fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h))

theorem gather_law (P : Pieces μ X) (s k : ℕ) :
    μ.map (gather X s k) = Measure.pi (fun _ : Fin k ↦ μ.map (X 0)) := by
  have h := (P.gather_indep s k).map_fun_eq_pi_map
    (fun i : Fin k ↦ (P.meas (s+i.val)).aemeasurable)
  exact h.trans (congrArg (fun p : Fin k → Measure E ↦ Measure.pi p)
    (funext fun i ↦ (P.same (s+i.val)).map_eq))

theorem gather_same (P : Pieces μ X) (s t k : ℕ) :
    IdentDistrib (gather X s k) (gather X t k) μ μ :=
  ⟨(P.gather_meas s k).aemeasurable,(P.gather_meas t k).aemeasurable,
    (P.gather_law s k).trans (P.gather_law t k).symm⟩

theorem disjoint_blocks (P : Pieces μ X) {s t k : ℕ} (h : s+k ≤ t) (l : ℕ) :
    IndepFun (gather X s k) (gather X t l) μ := by
  let f (z : Iio t → E) (i : Fin k) := z ⟨s+i.val,show s+i.val < t by omega⟩
  let g (z : Ici t → E) (i : Fin l) := z ⟨t+i.val,Nat.le_add_right _ _⟩
  have hf : Measurable f := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hg : Measurable g := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  exact (P.indep.indepFun_set (Iio t) (Ici t) (Set.Iio_disjoint_Ici le_rfl) P.meas).comp hf hg

/-- All of the last two groups are independent of the reserve. -/
theorem reserve_indep (P : Pieces μ X) (k : ℕ) :
    IndepFun (gather X 0 k) (fun ω ↦ (gather X k k ω, gather X (2*k) k ω)) μ := by
  let f (z : Iio k → E) (i : Fin k) := z ⟨0+i.val,show 0+i.val < k by omega⟩
  let g (z : Ici k → E) (i : Fin k) := z ⟨k+i.val,Nat.le_add_right _ _⟩
  let r (z : Ici k → E) (i : Fin k) := z ⟨2*k+i.val,show k ≤ 2*k+i.val by omega⟩
  have hf : Measurable f := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hg : Measurable g := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hr : Measurable r := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  exact (P.indep.indepFun_set (Iio k) (Ici k) (Set.Iio_disjoint_Ici le_rfl) P.meas).comp hf (hg.prodMk hr)

theorem trial_exact (P : Pieces μ X) (s k : ℕ) (hU : MeasurableSet U) :
    μ.real (trial X s k U) = 1 - (1-μ.real (X 0 ⁻¹' U))^k := by
  have : IsProbabilityMeasure μ := P.indep.isProbabilityMeasure
  have he : (trial X s k U)ᶜ = ⋂ i ∈ (Finset.univ : Finset (Fin k)),
      X (s+i.val) ⁻¹' Uᶜ := by
    ext ω
    simp [trial,pool,gather]
  have hp := (P.gather_indep s k).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun _ ↦ Uᶜ) (fun _ _ ↦ hU.compl)
  rw [← he] at hp
  have hq : μ (trial X s k U)ᶜ = (μ (X 0 ⁻¹' Uᶜ))^k := by
    refine hp.trans ?_
    have hr (i : Fin k) : μ (X (s+i.val) ⁻¹' Uᶜ) = μ (X 0 ⁻¹' Uᶜ) :=
      (P.same _).measure_mem_eq hU.compl
    simp only [hr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hv : μ.real (trial X s k U)ᶜ = (μ.real (X 0 ⁻¹' Uᶜ))^k := by
    rw [measureReal_def,hq,ENNReal.toReal_pow,measureReal_def]
  rw [probReal_compl_eq_one_sub (P.trial_meas s k hU),preimage_compl,
    probReal_compl_eq_one_sub (hU.preimage (P.meas 0))] at hv
  linarith

theorem trial_lower (P : Pieces μ X) (s : ℕ) (hk : 0 < k) (hU : MeasurableSet U)
    (h : a / (k:ℝ) ≤ μ.real (X 0 ⁻¹' U)) :
    1-exp (-a) ≤ μ.real (trial X s k U) := by
  have : IsProbabilityMeasure μ := P.indep.isProbabilityMeasure
  let p := μ.real (X 0 ⁻¹' U)
  have he : 1-p ≤ exp (-p) := by linarith only [add_one_le_exp (-p)]
  rw [P.trial_exact s k hU]
  refine sub_le_sub_left ((pow_le_pow_left₀ (sub_nonneg.mpr measureReal_le_one) he k).trans ?_) 1
  rw [← exp_nat_mul]
  apply exp_le_exp.mpr
  linarith only [(div_le_iff₀ (by positivity : 0 < (k:ℝ))).mp h]

theorem bonus_exact (P : Pieces μ X) (k : ℕ) (hU : MeasurableSet U) (hV : MeasurableSet V) :
    μ.real (bonus X k U V) = μ.real (trial X k k U) * μ.real (trial X (2*k) k V) := by
  have h := (P.disjoint_blocks (s := k) (t := 2*k) (k := k) (by omega) k)
    |>.measure_inter_preimage_eq_mul (pool k U) (pool k V) (pool_meas k hU) (pool_meas k hV)
  exact (congrArg ENNReal.toReal h).trans ENNReal.toReal_mul

theorem bonus_lower (P : Pieces μ X) (hk : 0 < k) (_ha : 0 < a) (hb : 0 < b)
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hu : a / (k:ℝ) ≤ μ.real (X 0 ⁻¹' U)) (hv : b / (k:ℝ) ≤ μ.real (X 0 ⁻¹' V)) :
    gain a b ≤ μ.real (bonus X k U V) := by
  rw [P.bonus_exact k hU hV]
  exact mul_le_mul (P.trial_lower k hk hU hu) (P.trial_lower (2*k) hk hV hv)
    (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) measureReal_nonneg

#print axioms bonus_lower
#print axioms reserve_indep
#print axioms gather_same
end Pieces
end
end KiwiLean.P5e.Bonus