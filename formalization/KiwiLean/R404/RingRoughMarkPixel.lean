import KiwiLean.R404.RingRoughMarkCell
import KiwiLean.R404.Dec25CorridorFiniteRaster

/-! Rasterization precedes integration of the marks. All raster
windows and terminals can thus be fixed before excluding their finitely
many boundary lines, and the same exclusion works for all paint radii. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Metric GPSRoom
open scoped Topology Classical

theorem axis_avoids {γ : ℝ} (gp : 0 < γ) (k : ℕ) (u : ℝ) :
    ∀ᵐ y : Tuple k, ∀ i, γ*(y i).1 ≠ u ∧ γ*(y i).2 ≠ u := by
  filter_upwards [marks_off_lines k (countable_singleton (u/γ))] with y off
  intro i
  exact ⟨fun eq => (off i).1 ((eq_div_iff gp.ne').mpr ((mul_comm _ γ).trans eq)),
    fun eq => (off i).2 ((eq_div_iff gp.ne').mpr ((mul_comm _ γ).trans eq))⟩

theorem pixel_avoids {γ : ℝ} (gp : 0 < γ) (k : ℕ) (p : Pixel) :
    ∀ᵐ y : Tuple k, ∀ i, dist (γ • y i) p.1 ≠ p.2 := by
  filter_upwards [axis_avoids gp k (p.1.1-p.2),axis_avoids gp k (p.1.1+p.2),
    axis_avoids gp k (p.1.2-p.2),axis_avoids gp k (p.1.2+p.2)] with y a b c d
  intro i eq
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at eq
  change max |γ*(y i).1-p.1.1| |γ*(y i).2-p.1.2| = p.2 at eq
  rcases max_choice |γ*(y i).1-p.1.1| |γ*(y i).2-p.1.2| with h | h <;> rw [h] at eq
  · rcases le_total 0 (γ*(y i).1-p.1.1) with pos | neg
    · rw [abs_of_nonneg pos] at eq; exact (b i).1 (by linarith only [eq])
    rw [abs_of_nonpos neg] at eq; exact (a i).1 (by linarith only [eq])
  rcases le_total 0 (γ*(y i).2-p.1.2) with pos | neg
  · rw [abs_of_nonneg pos] at eq; exact (d i).2 (by linarith only [eq])
  rw [abs_of_nonpos neg] at eq; exact (c i).2 (by linarith only [eq])

def hitsPixel (F : Finset Pixel) (z : ℝ × ℝ) : Prop := ∃ p ∈ F, z ∈ ball p.1 p.2

theorem paint_pixel {γ : ℝ} (gp : 0 < γ) (k : ℕ) (F : Finset Pixel) :
    ∀ᵐ y : Tuple k, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∀ i,
      ∀ x ∈ boxAround (points γ n y i) ⌊δ*meshRadius n⌋₊,
        x ∈ pixelSites F (meshRadius n) ↔ hitsPixel F (γ • y i) := by
  filter_upwards [eventually_all_finite F.finite_toSet |>.mpr
    (fun p _ => pixel_avoids gp k p)] with y off
  have stable (i : Fin k) (p : Pixel) (hp : p ∈ F) :
      ∀ᶠ z in 𝓝 (γ • y i), z ∈ ball p.1 p.2 ↔ γ • y i ∈ ball p.1 p.2 := by
    have lim := (continuous_id.dist (continuous_const (y:=p.1))).tendsto (γ • y i)
    rcases (off p hp i).lt_or_gt with lo | hi
    · filter_upwards [lim.eventually_lt_const lo] with z h
      exact iff_of_true h lo
    filter_upwards [lim.eventually_const_lt hi] with z h
    exact iff_of_false (not_lt.mpr h.le) (not_lt.mpr hi.le)
  have localP (i : Fin k) :
      ∀ᶠ z in 𝓝 (γ • y i), hitsPixel F z ↔ hitsPixel F (γ • y i) := by
    filter_upwards [(eventually_all_finite F.finite_toSet).mpr (stable i)] with z hz
    exact exists_congr fun p => and_congr_right (hz p)
  have lim (i : Fin k) : Tendsto (fun n => (meshRadius n)⁻¹ • latticeCoordinates (points γ n y i))
      atTop (𝓝 (γ • y i)) := by
    refine ((scale_ratio gp).smul ((tendsto_roundedCoordinates (y i)).comp (scale_big gp))).congr ?_
    intro n
    dsimp only [Function.comp_apply,roundedCoordinates,points]
    rw [smul_smul]
    congr 1
    field_simp [(scale_pos γ n).ne']
  have ok (i : Fin k) := paint_inside mesh_pos zero_lt_one (by simp) (lim i) (localP i)
  filter_upwards [eventually_all.mpr ok] with δ fine
  filter_upwards [eventually_all.mpr fine] with n good
  intro i x hx
  refine Iff.trans ?_ (good i x hx)
  simp only [pixelSites,mem_preimage,pixelUnion,mem_iUnion,exists_prop,axes_scaled,hitsPixel,
    latticeCoordinates,Prod.smul_mk,smul_eq_mul,div_eq_inv_mul]

#print axioms paint_pixel
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
