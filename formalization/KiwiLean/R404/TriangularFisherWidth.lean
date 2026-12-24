import KiwiLean.R404.TriangularShell

/-! R404: the literal FISHER selection of the reservoir width.
Small frequencies use floor(alpha |theta|^{-1/d}); higher frequencies
use t₀. All quantitative rounding and the large-scale grid cutoff
are verified. -/

noncomputable section

open Set
open scoped ENNReal Classical Real

namespace KiwiLean.R404.Triangular

theorem volumeExponent_pos : 0 < volumeExponent := by norm_num [volumeExponent]

def fisherFrequencyUnit (θ : ℝ) : ℝ := |θ| ^ (1 / volumeExponent)

def fisherFrequencyCutoff (α : ℝ) (t₀ : ℕ) : ℝ :=
  (α / (2*(t₀ : ℝ))) ^ volumeExponent

def fisherWidthCeiling (α : ℝ) (t₀ : ℕ) : ℝ :=
  max α ((t₀ : ℝ)*fisherFrequencyUnit Real.pi)

def fisherWidth (α : ℝ) (t₀ : ℕ) (θ : ℝ) : ℕ :=
  if |θ| ≤ fisherFrequencyCutoff α t₀ then ⌊α / fisherFrequencyUnit θ⌋₊ else t₀

theorem fisherFrequencyUnit_nonneg (θ : ℝ) : 0 ≤ fisherFrequencyUnit θ :=
  Real.rpow_nonneg (abs_nonneg _) _

theorem fisherFrequencyUnit_pos {θ : ℝ} (hθ : θ ≠ 0) : 0 < fisherFrequencyUnit θ :=
  Real.rpow_pos_of_pos (abs_pos.mpr hθ) _

theorem fisherFrequencyUnit_pow (θ : ℝ) : (fisherFrequencyUnit θ) ^ volumeExponent = |θ| := by
  unfold fisherFrequencyUnit
  rw [← Real.rpow_mul (abs_nonneg _), one_div, inv_mul_cancel₀ volumeExponent_pos.ne',Real.rpow_one]

theorem fisherFrequencyCutoff_pos {α : ℝ} {t₀ : ℕ} (hα : 0 < α) (ht₀ : 0 < t₀) :
    0 < fisherFrequencyCutoff α t₀ := by
  unfold fisherFrequencyCutoff
  positivity

theorem fisherFrequencyCutoff_le_pi {α : ℝ} {t₀ : ℕ} (hα : 0 < α) (ht₀ : 0 < t₀)
    (hπ : α ^ volumeExponent ≤ Real.pi) : fisherFrequencyCutoff α t₀ ≤ Real.pi := by
  apply (Real.rpow_le_rpow (by positivity) ?_ volumeExponent_pos.le).trans hπ
  exact div_le_self hα.le (by exact_mod_cast (show 1 ≤ 2*t₀ by omega))

theorem fisherWidthCeiling_pos {α : ℝ} (hα : 0 < α) (t₀ : ℕ) : 0 < fisherWidthCeiling α t₀ :=
  hα.trans_le (le_max_left _ _)

theorem fisherFrequencyUnit_le_cutoff_iff {θ α : ℝ} {t₀ : ℕ} (hα : 0 ≤ α) :
    fisherFrequencyUnit θ ≤ α / (2*(t₀ : ℝ)) ↔ |θ| ≤ fisherFrequencyCutoff α t₀ := by
  rw [← fisherFrequencyUnit_pow θ]
  exact (Real.rpow_le_rpow_iff (fisherFrequencyUnit_nonneg θ) (by positivity) volumeExponent_pos).symm

theorem fisherWidth_ge_base {θ α : ℝ} {t₀ : ℕ} (hθ : θ ≠ 0) (hα : 0 < α) (ht₀ : 0 < t₀) :
    t₀ ≤ fisherWidth α t₀ θ := by
  unfold fisherWidth
  split_ifs with h
  · have hU := (fisherFrequencyUnit_le_cutoff_iff hα.le).mpr h
    have hu : 0 < fisherFrequencyUnit θ := fisherFrequencyUnit_pos hθ
    have ht' : 0 < (t₀ : ℝ) := by exact_mod_cast ht₀
    apply (Nat.le_floor_iff (by positivity)).mpr
    apply (le_div_iff₀ hu).mpr
    have htU : fisherFrequencyUnit θ * (2*(t₀ : ℝ)) ≤ α := (le_div_iff₀ (by positivity)).mp hU
    nlinarith
  · exact le_rfl

theorem fisherWidth_mul_unit_le_ceiling {θ α : ℝ} {t₀ : ℕ} (hθ : θ ≠ 0)
    (hα : 0 < α) (hπ : |θ| ≤ Real.pi) :
    (fisherWidth α t₀ θ : ℝ) * fisherFrequencyUnit θ ≤ fisherWidthCeiling α t₀ := by
  have hu := fisherFrequencyUnit_pos hθ
  unfold fisherWidth
  split_ifs with h
  · have hfl : (⌊α / fisherFrequencyUnit θ⌋₊ : ℝ) ≤ α / fisherFrequencyUnit θ :=
      Nat.floor_le (by positivity)
    exact ((le_div_iff₀ hu).mp hfl).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold fisherFrequencyUnit
    rw [abs_of_pos Real.pi_pos]
    exact Real.rpow_le_rpow (abs_nonneg _) hπ (by positivity [volumeExponent_pos])

/-- The factor 2 lost by rounding is the only loss in the lower
moderate-frequency phase window. -/
theorem fisherWidth_moderate_window {θ α : ℝ} {t₀ : ℕ} (hθ : θ ≠ 0)
    (hα : 0 < α) (ht₀ : 0 < t₀) (hsmall : |θ| ≤ fisherFrequencyCutoff α t₀) :
    (α / 2) ^ volumeExponent ≤ |θ| * (fisherWidth α t₀ θ : ℝ)^volumeExponent ∧
      |θ| * (fisherWidth α t₀ θ : ℝ)^volumeExponent ≤ α ^ volumeExponent := by
  let u := fisherFrequencyUnit θ
  have hu : 0 < u := fisherFrequencyUnit_pos hθ
  have hU : u ≤ α / (2*(t₀ : ℝ)) := (fisherFrequencyUnit_le_cutoff_iff hα.le).mpr hsmall
  have ht' : 1 ≤ (t₀ : ℝ) := by exact_mod_cast ht₀
  have hX : 2 ≤ α / u := by
    apply (le_div_iff₀ hu).mpr
    have h := (le_div_iff₀ (by positivity : 0 < 2*(t₀ : ℝ))).mp hU
    nlinarith
  let t := ⌊α/u⌋₊
  have ht : fisherWidth α t₀ θ = t := by simp only [fisherWidth,ite_eq_left hsmall]; rfl
  have hfl : (t : ℝ) ≤ α/u := Nat.floor_le (by positivity)
  have hfl' : α/u < (t : ℝ)+1 := Nat.lt_floor_add_one _
  have hLo : α / 2 ≤ (t : ℝ)*u := by
    have h := mul_le_mul_of_nonneg_right (show (α/u)/2 ≤ (t : ℝ) by linarith) hu.le
    have he : (α/u)/2*u = α/2 := by field_simp
    rwa [he] at h
  have hHi : (t : ℝ)*u ≤ α := (le_div_iff₀ hu).mp hfl
  have he : |θ| * (t : ℝ)^volumeExponent = ((t : ℝ)*u)^volumeExponent := by
    rw [Real.mul_rpow (Nat.cast_nonneg _) hu.le,fisherFrequencyUnit_pow θ,mul_comm]
  rw [ht,he]
  exact ⟨Real.rpow_le_rpow (by positivity) hLo volumeExponent_pos.le,
    Real.rpow_le_rpow (by positivity) hHi volumeExponent_pos.le⟩

theorem enough_columns_of_large_frequencyScale {s t₀ : ℕ} {θ α : ℝ} (hθ : θ ≠ 0) (hα : 0 < α)
    (hπ : |θ| ≤ Real.pi) (hbig : 1920*fisherWidthCeiling α t₀ < (4*(s : ℝ))*fisherFrequencyUnit θ) :
    480*fisherWidth α t₀ θ ≤ s := by
  have hu := fisherFrequencyUnit_pos hθ
  have hW := fisherWidth_mul_unit_le_ceiling (t₀ := t₀) hθ hα hπ
  by_contra! h
  have hh : (s : ℝ) < 480*(fisherWidth α t₀ θ : ℝ) := by exact_mod_cast h
  have hR := mul_lt_mul_of_pos_right hh hu
  nlinarith

#print axioms fisherWidth_ge_base
#print axioms fisherWidth_moderate_window
#print axioms enough_columns_of_large_frequencyScale

end KiwiLean.R404.Triangular
