import KiwiLean.S0005.CutClock

/-! # Single and paired probabilities of successful escapes -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory Real Set Filter
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ} {A : ℕ → Set Ω} {D : ℝ}

def attempt (W : ℝ → Ω → ℂ) (A : ℕ → Set Ω) (D T : ℝ) (i : ℕ) :=
  A i ∩ watch W (diskSize D i) (instant D i) T

theorem attempt_past (i : ℕ) (p : Past W (instant D i) (A i)) {T : ℝ}
    (l : instant D i ≤ T) : Past W T (attempt W A D T i) :=
  (p.later l).inter (watch_past W _ (instant_pos D i).le T)

theorem attempt_short {i : ℕ} {ω : Ω}
    (c : ContinuousOn (fun u => W u ω) (Icc (0:ℝ) 1))
    (ok : ω ∈ attempt W A D 1 i) {T : ℝ} (t : T ≤ 1) : ω ∈ attempt W A D T i :=
  ⟨ok.1, (watch_iff (instant_pos D i).le t c).mpr fun u hu =>
    (watch_iff (instant_pos D i).le le_rfl c).mp ok.2 u ⟨hu.1,hu.2.trans t⟩⟩

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

structure Starts (μ : Measure Ω) (W : ℝ → Ω → ℂ) (A : ℕ → Set Ω) (D q : ℝ) : Prop where
  size : 1 ≤ D
  positive : 0 < q
  past : ∀ i, Past W (instant D i) (A i)
  mass : ∀ i, q ≤ μ.real (A i)
  range : ∀ i, ∀ ω ∈ A i,
    ‖W (instant D i) ω‖^2 ∈ Icc (4*diskSize D i) (16*diskSize D i)

namespace Starts

variable {q : ℝ} (a : Starts μ W A D q) (h : Brownian μ W)
include a h

theorem lower (i : ℕ) :
    (q/20/(D+104)) * coeffAt i ≤ μ.real (attempt W A D 1 i) := by
  have b := escape_lower h (instant_mem a.size i) (size_pos a.size i) (size_small a.size i)
    (a.past i) (sample_countable _ _) (sample_sub _ _) (fun ω hw => (a.range i ω hw).1)
  have e : q/20 ≤ μ.real (attempt W A D 1 i) * ((D+104)*(i+1)) := by
    apply le_trans _ (b.trans (mul_le_mul_of_nonneg_left (log_cost a.size i) measureReal_nonneg))
    linarith [a.mass i]
  have dp : 0 < D+104 := by linarith [a.size]
  rw [coeffAt,← mul_div_assoc,mul_one,div_div,div_le_iff₀ (by positivity)]
  exact e

theorem pair_raw {i j : ℕ} (ij : i < j) :
    μ.real (attempt W A D 1 i ∩ attempt W A D 1 j) * ((i:ℝ)+1) * (((j-i:ℕ):ℝ)+1)
      ≤ 386^2 := by
  have half := instant_half a.size ij
  have d : instant D j ≤ instant D i := by linarith [instant_pos D j]
  let B := attempt W A D (instant D i) j
  have p := watch_upper (B:=B) h (instant_pos D j).le half (instant_mem a.size i).2
    (size_pos a.size j) (a.past j) (fun ω hw => (a.range j ω hw).2)
    (Eventually.of_forall fun _ hw => hw)
  have one : μ.real (A j) ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have v : μ.real (A i ∩ B) * (((j-i:ℕ):ℝ)+1) ≤ 386 := by
    have e := (mul_le_mul (measureReal_mono (μ:=μ) (inter_subset_right (s:=A i) (t:=B)))
      (log_gap a.size ij) (by positivity) measureReal_nonneg).trans p
    linarith
  have m : Past W (instant D i) (A i ∩ B) := (a.past i).inter (attempt_past j (a.past j) d)
  let U := attempt W A D 1 i ∩ attempt W A D 1 j
  have endp := watch_upper (B:=U) h (instant_pos D i).le (instant_small a.size i)
    le_rfl (size_pos a.size i) m (fun ω hw => (a.range i ω hw.1).2) (by
      filter_upwards [h.continuous] with ω c hw
      exact ⟨⟨hw.1.1,attempt_short c hw.2 (instant_mem a.size i).2⟩,hw.1.2⟩)
  have u := (mul_le_mul_of_nonneg_left (log_horizon a.size i) measureReal_nonneg).trans endp
  apply (mul_le_mul_of_nonneg_right u (by positivity)).trans
  rw [mul_right_comm]
  nlinarith only [v]

theorem positive_frequent :
    0 < μ.real (limsup (attempt W A D 1) atTop) := by
  let c := q/20/(D+104)
  have cp : 0 < c := by unfold c; have := a.positive; have := a.size; positivity
  let C := 1+386^2/c
  have large : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have m (i : ℕ) := (attempt_past i (a.past i) (instant_mem a.size i).2).meas h
  apply frequent_positive m cp (zero_lt_one.trans_le large) (a.lower h)
  intro i j ij
  rcases ij.eq_or_lt with rfl | lt
  · rw [inter_self, Nat.sub_self]
    simp only [coeffAt,Nat.cast_zero,zero_add,div_one,mul_one]
    exact le_mul_of_one_le_left measureReal_nonneg large
  let E := attempt W A D 1
  have low : c ≤ μ.real (E i) * ((i:ℝ)+1) := by
    have e := a.lower h i
    rwa [coeffAt,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at e
  have prod : (386:ℝ)^2 ≤ C * (μ.real (E i) * ((i:ℝ)+1)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left low (zero_le_one.trans large))
    unfold C
    rw [add_mul,div_mul_cancel₀ _ cp.ne']
    linarith
  rw [coeffAt,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < i+1 by positivity)
  rw [mul_right_comm,mul_assoc C]
  exact (a.pair_raw h lt).trans prod

#print axioms positive_frequent
#print axioms lower
#print axioms pair_raw
end Starts
end KiwiLean.S0005.Cut
