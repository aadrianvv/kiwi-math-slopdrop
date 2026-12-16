import KiwiLean.R191.GateProbability

/-!
# R191: signed local tests

Normalize the positive and negative tip cells separately to have the
same signed mass. The statistic searches all labels for the distinguished
tip; the gate event forces at most one label to contribute. In particular
the sum is bounded by one and is insensitive to the positions of all
points outside the cap.
-/

set_option autoImplicit false
open MeasureTheory Finset

noncomputable section

namespace KiwiLean.R191.GatePack

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {C : Set E} {d m : ℕ} {u : ℝ}
  (P : GatePack μ C d u)

/-- Both terms have integral u. -/
def charge (x : E) :=
  P.plus.indicator (fun _ => u / μ.real P.plus) x -
    P.minus.indicator (fun _ => u / μ.real P.minus) x

theorem charge_measurable : Measurable P.charge :=
  (measurable_const.indicator P.measurable_plus).sub
    (measurable_const.indicator P.measurable_minus)

theorem charge_zero {x : E} (hx : x ∉ C) : P.charge x = 0 := by
  simp [charge,mt (P.plus_sub (a := x)) hx,mt (P.minus_sub (a := x)) hx]

theorem charge_abs (hu : 0 < u) (x : E) : |P.charge x| ≤ 1 := by
  have hp := hu.trans_le P.plus_mass
  have hm := hu.trans_le P.minus_mass
  by_cases h : x ∈ P.plus
  · have h' := Set.disjoint_left.mp P.tips_disjoint h
    simpa [charge,h,h',abs_of_pos (div_pos hu hp)] using (div_le_one hp).mpr P.plus_mass
  by_cases h' : x ∈ P.minus
  · simpa [charge,h,h',abs_of_pos (div_pos hu hm)] using (div_le_one hm).mpr P.minus_mass
  simp [charge,h,h']

theorem occupied_charge_zero {y : Fin m → E} (h : P.occupied y) (i : Fin m) :
    P.charge (y i) = 0 := by
  obtain ⟨σ,hσ,hout⟩ := h
  by_cases hi : i ∈ Set.range σ
  · obtain ⟨j,rfl⟩ := hi
    have hp := Set.disjoint_right.mp (P.plus_gate j) (hσ j)
    have hm := Set.disjoint_right.mp (P.minus_gate j) (hσ j)
    simp [charge,hp,hm]
  exact P.charge_zero (hout i hi)

private theorem occupied_transfer {y y' : Fin m → E}
    (h : ∀ j, y j = y' j ∨ y j ∉ C ∧ y' j ∉ C) (hy : P.occupied y) :
    P.occupied y' := by
  obtain ⟨σ,hσ,hout⟩ := hy
  refine ⟨σ,fun i => ?_,fun j hj => ?_⟩
  · rcases h (σ i) with h' | h'
    · rw [← h']; exact hσ i
    · exact (h'.1 (P.gate_sub i (hσ i))).elim
  · rcases h j with h' | h'
    · exact h' ▸ hout j hj
    · exact h'.2

/-- A candidate label carries signed charge if all the others have
exactly the gate pattern. -/
def term (j : Fin (m+1)) (y : Fin (m+1) → E) :=
  {z : Fin m → E | P.occupied z}.indicator (fun _ => P.charge (y j)) (j.removeNth y)

/-- Local signed test on a sample of m+1 points. -/
def test (m : ℕ) (y : Fin (m+1) → E) := ∑ j, P.term j y

theorem term_measurable (j : Fin (m+1)) : Measurable (P.term j) := by
  have hd : Measurable (fun y : Fin (m+1) → E => j.removeNth y) :=
    Measurable.of_eval (fun i => measurable_pi_apply (j.succAbove i))
  have he : P.term j = {y : Fin (m+1) → E | P.occupied (j.removeNth y)}.indicator
      (fun y => P.charge (y j)) := by ext y; simp [term,Set.indicator]
  rw [he]
  exact (P.charge_measurable.comp (measurable_pi_apply j)).indicator (hd P.occupied_measurable)

theorem test_measurable (m : ℕ) : Measurable (P.test m) :=
  Finset.measurable_fun_sum _ (fun j _ => P.term_measurable j)

theorem term_abs (hu : 0 < u) (j : Fin (m+1)) (y : Fin (m+1) → E) : |P.term j y| ≤ 1 := by
  by_cases h : P.occupied (j.removeNth y)
  · simpa [term,h] using P.charge_abs hu (y j)
  simp [term,h]

theorem test_abs (hu : 0 < u) (m : ℕ) (y : Fin (m+1) → E) : |P.test m y| ≤ 1 := by
  by_cases h : ∃ j, P.term j y ≠ 0
  · obtain ⟨j,hj⟩ := h
    have hocc : P.occupied (j.removeNth y) := by
      by_contra hn
      simp [term,hn] at hj
    have ho (i : Fin (m+1)) (_ : i ∈ univ) (hi : i ≠ j) : P.term i y = 0 := by
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
      have hh := P.occupied_charge_zero hocc k
      rw [Fin.removeNth_apply] at hh
      simp [term,hh]
    rw [test,sum_eq_single_of_mem j (mem_univ _) ho]
    exact P.term_abs hu j y
  push Not at h
  simp [test,h]

theorem test_congr {y y' : Fin (m+1) → E}
    (h : ∀ j, y j = y' j ∨ y j ∉ C ∧ y' j ∉ C) : P.test m y = P.test m y' := by
  refine sum_congr rfl fun j _ => ?_
  have hq : P.charge (y j) = P.charge (y' j) := by
    rcases h j with h' | h'
    · rw [h']
    · rw [P.charge_zero h'.1,P.charge_zero h'.2]
  have hg : P.occupied (j.removeNth y) ↔ P.occupied (j.removeNth y') := by
    refine ⟨P.occupied_transfer (fun i => h (j.succAbove i)),P.occupied_transfer ?_⟩
    intro i
    exact (h (j.succAbove i)).imp Eq.symm And.symm
  by_cases hh : P.occupied (j.removeNth y)
  · simp [term,hq,hh,hg.mp hh]
  · simp [term,hh,mt hg.mpr hh]

variable [IsProbabilityMeasure μ]

theorem test_memLp (hu : 0 < u) (m : ℕ) : MemLp (P.test m) 2 (iid μ (m+1)) :=
  MemLp.of_bound (P.test_measurable m).aestronglyMeasurable 1
    (.of_forall fun y => by simpa only [Real.norm_eq_abs] using P.test_abs hu m y)

theorem charge_memLp (hu : 0 < u) : MemLp P.charge 2 μ :=
  MemLp.of_bound P.charge_measurable.aestronglyMeasurable 1
    (.of_forall fun y => by simpa only [Real.norm_eq_abs] using P.charge_abs hu y)

theorem charge_mean (hu : 0 < u) : (∫ x, P.charge x ∂μ) = 0 := by
  have hp := hu.trans_le P.plus_mass
  have hm := hu.trans_le P.minus_mass
  unfold charge
  rw [integral_sub ((integrable_const _).indicator P.measurable_plus)
    ((integrable_const _).indicator P.measurable_minus),
    integral_indicator_const _ P.measurable_plus,integral_indicator_const _ P.measurable_minus,
    smul_eq_mul,smul_eq_mul,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hm.ne',sub_self]

end KiwiLean.R191.GatePack
