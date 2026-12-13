module

public import KiwiLean.P5a.Regime
public import KiwiLean.P5a.AllocationBounds

/-!
# Support of the actual child law

On a good transcript the counts agree with the rounded survival allocation.
On a bad transcript all counts are zero. The probability of a bad chosen
transcript is bounded by that of an error in any candidate transcript.
-/

@[expose] public section

namespace KiwiLean.P5a.Query.Regime

open MeasureTheory ProbabilityTheory Finset

variable {D δ : ℝ} {k m a h : ℕ} (w : Regime D k m a h δ)

theorem child_le (x : Grid → ℕ) (i : ℕ) (hi : i < k) :
    w.window.child (threshold k m) x i ≤ 2 * m := by
  rw [Window.child]
  split
  · rename_i hg
    exact (Nat.sub_le _ _).trans (w.window.count_le hg w.high hi)
  · exact Nat.zero_le _

theorem child_density (hD : 5 ≤ D) (x : Grid → ℕ)
    (hg : w.window.good (threshold k m) x) (i : ℕ) (hi : i < k) :
    D / 2 ≤ (w.window.child (threshold k m) x i : ℝ) / a ∧
      (w.window.child (threshold k m) x i : ℝ) / a ≤ 2 * D := by
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr w.window.pos
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (w.window.pos.trans_le w.window.roots)
  have ha : 1 ≤ (a : ℝ) := by exact_mod_cast w.child
  have ha' : 0 < (a : ℝ) := by linarith
  let p := i / (k : ℝ)
  let y := ↑(i + 1 : ℕ) / (k : ℝ)
  have hstep : y - p = 1 / k := by
    unfold p y
    rw [Nat.cast_succ, add_div, add_sub_cancel_left]
  have hnom : (m : ℝ) * (y - p) = D * a := by
    rw [hstep, w.density]
    field_simp
  have hlarge : 5 ≤ (m : ℝ) * (y - p) := by
    rw [hnom]
    exact hD.trans (le_mul_of_one_le_right (by linarith) ha)
  have hgood : |(w.window.count (threshold k m) x i : ℝ) -
      m * profile (w.window.chosen x) δ h p| ≤ m * (y - p) / 100 := by
    rw [hstep, ← mul_div_assoc, mul_one, div_div, mul_comm (k : ℝ) 100]
    exact hg i hi
  have hy : y ≤ 1 := (div_le_one hk).mpr (by exact_mod_cast hi)
  obtain ⟨hl, hu⟩ := allocated_support (w.window.chosen x) w.window.amplitude.le w.slope
    (show 0 ≤ p by unfold p; positivity) (sub_pos.mp (by rw [hstep]; positivity)) hy hm hlarge hgood
  rw [hnom] at hl
  rw [mul_assoc, hnom] at hu
  rw [Window.child, ite_eq_left hg, w.window.reserve_eq hg w.high hi, le_div_iff₀ ha',
    div_le_iff₀ ha']
  constructor <;> linarith only [hl, hu]

theorem child_support (hD : 5 ≤ D) (x : Grid → ℕ) (i : ℕ) (hi : i < k) :
    w.window.child (threshold k m) x i = 0 ∨
    D / 2 ≤ (w.window.child (threshold k m) x i : ℝ) / a ∧
      (w.window.child (threshold k m) x i : ℝ) / a ≤ 2 * D := by
  by_cases hg : w.window.good (threshold k m) x
  · exact Or.inr (w.child_density hD x hg i hi)
  · exact Or.inl (by rw [Window.child, ite_eq_right hg])

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Grid → Ω → ℕ}

theorem child_meas (hm : ∀ j, Measurable (Z j)) (i : ℕ) :
    Measurable (fun ω => w.window.child (threshold k m) (array Z ω) i) :=
  (w.window.measurable_child _ _).comp (show Measurable (array Z) from Measurable.of_eval hm)

theorem chosen_failure (hz : iIndepFun Z μ) (hm : ∀ j, Measurable (Z j))
    (hl : ∀ j l, μ.real {ω | Z j ω = l} = generationMass a l) :
    μ.real {ω | w.window.good (threshold k m) (array Z ω)}ᶜ ≤ 1 / D^20 := by
  have : IsProbabilityMeasure μ := hz.isProbabilityMeasure
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) (w.failure hz hm hl)
  intro ω hbad hs
  apply hbad
  intro i hi
  rw [w.window.count_eq]
  exact w.window.chosen_error hs hi

/-- The average of the zero-count indicators is exactly the indicator
of a failure of the chosen transcript. -/
theorem child_failure (hD : 5 ≤ D) (hz : iIndepFun Z μ) (hm : ∀ j, Measurable (Z j))
    (hl : ∀ j l, μ.real {ω | Z j ω = l} = generationMass a l) :
    (∫ ω, (∑ i ∈ range k, if w.window.child (threshold k m) (array Z ω) i = 0
      then (1 : ℝ) else 0) / (k : ℝ) ∂μ) ≤ 1 / D^20 := by
  let G := {ω | w.window.good (threshold k m) (array Z ω)}
  have hZ : Measurable (array Z) := Measurable.of_eval hm
  have hG : MeasurableSet G := hZ (w.window.measurable_good _)
  refine le_trans (le_of_eq ?_) (w.chosen_failure hz hm hl)
  rw [← integral_indicator_one hG.compl]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ω => ?_
  dsimp only
  by_cases hg : ω ∈ G
  · rw [Set.indicator_of_notMem (show ω ∉ Gᶜ from fun h => h hg)]
    rw [sum_eq_zero, zero_div]
    intro i hi
    apply ite_eq_right
    intro he
    have hd := (w.child_density hD _ hg i (mem_range.mp hi)).1
    rw [he, Nat.cast_zero, zero_div] at hd
    linarith
  · rw [Set.indicator_of_mem (show ω ∈ Gᶜ from hg)]
    change ¬ w.window.good _ _ at hg
    simp [Window.child, hg, div_self (Nat.cast_ne_zero.mpr w.window.pos.ne' : (k : ℝ) ≠ 0)]

end KiwiLean.P5a.Query.Regime
