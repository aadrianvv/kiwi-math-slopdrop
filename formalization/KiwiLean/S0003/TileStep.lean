import KiwiLean.S0003.SiteResolution

/-! Piecewise-constant quadrature on a finite lattice sample.
Half-open cells give an exact integral even on grid faces. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {d : ℕ} {h : ℝ} {x : Coord d} {i : Label d}

def tile (h : ℝ) (i : Label d) : Set (Coord d) :=
  univ.pi fun k => Ico (site h i k) (site h i k + h)

def tileStep (h : ℝ) (s : Finset (Label d)) (f : Coord d → ℝ) (x : Coord d) :=
  ∑ i ∈ s, (tile h i).indicator (fun _ => f (site h i)) x

lemma tile_meas (h : ℝ) (i : Label d) : MeasurableSet (tile h i) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma tile_volume (h : ℝ) (i : Label d) :
    volume (tile h i) = (ENNReal.ofReal h)^d := by
  rw [tile,volume_pi_pi]
  simp [Real.volume_Ico]

lemma mem_tile (p : 0 < h) : x ∈ tile h i ↔ toSite x h = i := by
  rw [←ofLex_inj,funext_iff]
  simp only [tile,mem_univ_pi,mem_Ico,site,toSite,ofLex_toLex,Int.floor_eq_iff,
    div_lt_iff₀' p,le_div_iff₀' p,mul_add,mul_one]
  rfl

lemma tile_close (p : 0 < h) (e : x ∈ tile h i) : dist x (site h i) ≤ h := by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg p.le]
  intro k
  obtain ⟨l,r⟩ := e k (mem_univ k)
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr l)]
  linarith

lemma step_at (p : 0 < h) (s : Finset (Label d)) (f : Coord d → ℝ) (x : Coord d) :
    tileStep h s f x = if toSite x h ∈ s then f (site h (toSite x h)) else 0 := by
  unfold tileStep
  simp [indicator,mem_tile p]

lemma step_integrable (h : ℝ) (s : Finset (Label d)) (f : Coord d → ℝ) :
    Integrable (tileStep h s f) volume := by
  apply integrable_finsetSum
  intro i _
  exact (integrableOn_const (by rw [tile_volume h];finiteness :
    volume (tile h i) ≠ ⊤)).integrable_indicator (tile_meas h i)

lemma step_integral (p : 0 < h) (s : Finset (Label d)) (f : Coord d → ℝ) :
    (∫ x, tileStep h s f x) = h^d * ∑ i ∈ s, f (site h i) := by
  unfold tileStep
  rw [integral_finsetSum,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator (tile_meas h i),setIntegral_const,measureReal_def,tile_volume h,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal p.le,smul_eq_mul]
  intro i _
  exact (integrableOn_const (by rw [tile_volume h];finiteness :
    volume (tile h i) ≠ ⊤)).integrable_indicator (tile_meas h i)

end Arrangement
end KiwiLean.S0003
