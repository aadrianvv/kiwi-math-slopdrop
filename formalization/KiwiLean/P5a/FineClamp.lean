module

public import KiwiLean.P5a.OccupationGlobal
public import KiwiLean.P5a.UpperReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Localizing the fine-bin budget to one padded root

Each endpoint clock increases when moved towards the current position
without crossing it.  If the path stays one unit inside the root, clamping
every target to the root therefore improves both endpoint clocks.
-/

@[expose] public section
namespace KiwiLean.P5a

open Finset MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section Clock
variable [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Integrable Y μ)
include hY

theorem clock_le_of_toward_zero {x y : ℝ} (hxy : |x - y| + |y| = |x|) :
    clock μ Y x ≤ clock μ Y y := by
  have hi (a : ℝ) : Integrable (fun ω => |a + Y ω|) μ :=
    ((integrable_const a).add hY).abs
  have h : (∫ ω, |x + Y ω| ∂μ) ≤ ∫ ω, |x - y| + |y + Y ω| ∂μ := by
    refine integral_mono (hi x) ((integrable_const _).add (hi y)) ?_
    intro ω
    change |x + Y ω| ≤ |x - y| + |y + Y ω|
    rw [show x + Y ω = (x - y) + (y + Y ω) by ring]
    exact abs_add_le _ _
  rw [integral_add (integrable_const _) (hi y), integral_const, probReal_univ, one_smul] at h
  unfold clock
  linarith only [h, hxy]

theorem clock_mono_nonpos : MonotoneOn (clock μ Y) (Set.Iic 0) := by
  intro x hx y hy hxy
  apply clock_le_of_toward_zero hY
  rw [abs_of_nonpos (sub_nonpos.mpr hxy), abs_of_nonpos (Set.mem_Iic.mp hx),
    abs_of_nonpos (Set.mem_Iic.mp hy)]
  ring

theorem clock_antitone_nonneg : AntitoneOn (clock μ Y) (Set.Ici 0) := by
  intro x hx y hy hxy
  apply clock_le_of_toward_zero hY
  rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (Set.mem_Ici.mp hx),
    abs_of_nonneg (Set.mem_Ici.mp hy)]
  ring

theorem cellClock_le_clamp {r u : ℤ} (hru : r ≤ u) {x : ℝ}
    (hx : (r:ℝ) + 1 ≤ x) (hx' : x ≤ (u:ℝ)) (a : ℤ) :
    cellClock (clock μ Y) a x ≤ cellClock (clock μ Y) (max r (min a u)) x := by
  rcases le_total a r with h | h
  · rw [min_eq_left (h.trans hru), max_eq_left h]
    have he : (a:ℝ) ≤ r := by exact_mod_cast h
    unfold cellClock
    push_cast
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply add_le_add <;> apply clock_antitone_nonneg hY <;>
      (try simp only [Set.mem_Ici]) <;> linarith only [he, hx]
  · rcases le_total a u with hu | hu
    · rw [min_eq_left hu, max_eq_right h]
    rw [min_eq_right hu, max_eq_right hru]
    have he : (u:ℝ) ≤ a := by exact_mod_cast hu
    unfold cellClock
    push_cast
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply add_le_add <;> apply clock_mono_nonpos hY <;>
      (try simp only [Set.mem_Iic]) <;> linarith only [he, hx']

end Clock

/-- The free choice of a translated root cannot improve the score when
the prescribed root contains the path with a full cell of padding. -/
theorem ClockLaw.maxOccupation_le_root {X : ℕ → Ω → ℝ} (h : ClockLaw X μ)
    {r : ℤ} {H n : ℕ} (hH : 0 < H) (S : ℕ → ℝ)
    (hr : ∀ t < n, (r:ℝ) + 1 ≤ S t ∧ S t ≤ (r:ℝ) + H - 1) :
    maxOccupation (clock μ (X 0)) S n H ≤ occupation (clock μ (X 0)) S n r H := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  apply ciSup_le
  intro j
  obtain ⟨z, hz, he⟩ := occupation_attained (clock μ (X 0)) S n j hH
  let u : ℤ := r + H - 1
  have hu : r ≤ u := by unfold u; omega
  have hc : IsSchedule r H (fun t => max r (min (z t) u)) := by
    refine ⟨fun s t hst => max_le_max le_rfl (min_le_min (hz.1 hst) le_rfl), fun t => ?_⟩
    rw [mem_Ico]
    dsimp [u]
    omega
  rw [he]
  refine le_trans ?_ (scheduleScore_le_occupation _ _ _ hc)
  apply sum_le_sum
  intro t ht
  obtain ⟨h₁, h₂⟩ := hr t (mem_range.mp ht)
  have h₃ : S t ≤ (u:ℝ) := by unfold u; push_cast; exact h₂
  exact cellClock_le_clamp (h.square.integrable (by norm_num)) hu h₁ h₃ (z t)

end KiwiLean.P5a
