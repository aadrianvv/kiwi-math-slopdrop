import KiwiLean.R404.DrivePanelGeometry
import KiwiLean.R404.DriveProbeRegular

/-! Physical embedding of an integer terminal at fixed relative
scale. The terminal may be a rectangle, a segment or a singleton. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric QuadLimit
namespace Rhombus
open Square GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

def embed (k : ℕ) (u : ℝ × ℝ) : ℂ :=
  ⟨(u.1+u.2/2)/k,(sqrt 3*u.2/2)/k⟩

def window (k : ℕ) (P : Rect) :=
  embed k '' (Icc (P.xlo:ℝ) P.xhi ×ˢ Icc (P.ylo:ℝ) P.yhi)

theorem embed_cont (k : ℕ) : Continuous (embed k) := by
  have c : Continuous (fun x => ((embed k x).re:ℂ) + ((embed k x).im:ℂ) * Complex.I) := by
    unfold embed
    dsimp
    fun_prop
  simpa only [Complex.re_add_im] using c

theorem window_compact (k : ℕ) (P : Rect) : IsCompact (window k P) :=
  (isCompact_Icc.prod isCompact_Icc).image (embed_cont k)

theorem window_connected (k : ℕ) (P : Rect) : IsPreconnected (window k P) :=
  (isPreconnected_Icc.prod isPreconnected_Icc).image _ (embed_cont k).continuousOn

theorem window_mem {x : Site} {P : Rect} (h : x ∈ P.sites) (k : ℕ) :
    embed k (x.1,x.2) ∈ window k P :=
  mem_image_of_mem _ ⟨⟨by dsimp;exact_mod_cast h.1,by dsimp;exact_mod_cast h.2.1⟩,
    ⟨by dsimp;exact_mod_cast h.2.2.1,by dsimp;exact_mod_cast h.2.2.2⟩⟩

theorem window_zero {P : Rect} (h : 0 ∈ P.sites) (k : ℕ) : 0 ∈ window k P := by
  have eq : embed k (↑(0:Site).1,↑(0:Site).2) = 0 := by apply Complex.ext <;> simp [embed]
  rw [← eq]
  exact window_mem h k

variable {k n : ℕ} {P : Rect}

theorem embed_coord (k : ℕ) (u : ℝ × ℝ) :
    coord true (embed k u) = u.1/k ∧ coord false (embed k u) = u.2/k := by
  have sp : 0 < sqrt 3 := by positivity
  simp only [coord,embed,ite_true,Bool.false_eq_true,ite_false]
  constructor <;> field_simp
  ring

theorem InteriorPort.sub (a : InteriorPort k P) (kp : 0 < k) :
    window k P ⊆ Square.core 1 := by
  rintro _ ⟨u,⟨⟨l,r⟩,⟨b,t⟩⟩,rfl⟩ s
  have pos : (0:ℝ) < k := by exact_mod_cast kp
  have xl : -(k:ℝ) < P.xlo := by exact_mod_cast a.xl
  have xh : (P.xhi:ℝ) < k := by exact_mod_cast a.xh
  have yl : -(k:ℝ) < P.ylo := by exact_mod_cast a.yl
  have yh : (P.yhi:ℝ) < k := by exact_mod_cast a.yh
  cases s <;> rw [abs_lt] <;> simp only [(embed_coord k u).1,(embed_coord k u).2,
    lt_div_iff₀ pos,div_lt_iff₀ pos] <;> constructor <;> linarith

theorem center_in_window (kp : 0 < k) (np : 0 < n) {x : Site} (m : x ∈ (stretch P n).sites) :
    center x ∈ expand (k*n) '' window k P := by
  have pos : (0:ℝ) < n := by exact_mod_cast np
  let u := ((x.1:ℝ)/n,(x.2:ℝ)/n)
  refine ⟨embed k u,mem_image_of_mem _ ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩
  · exact (le_div_iff₀ pos).mpr (by exact_mod_cast m.1)
  · exact (div_le_iff₀ pos).mpr (by exact_mod_cast m.2.1)
  · exact (le_div_iff₀ pos).mpr (by exact_mod_cast m.2.2.1)
  · exact (div_le_iff₀ pos).mpr (by exact_mod_cast m.2.2.2)
  have kp' : (0:ℝ) < k := by exact_mod_cast kp
  apply Complex.ext
  · simp only [expand,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change _ = (x.1:ℝ)+x.2/2
    simp only [embed,u,Nat.cast_mul]
    field_simp
  simp only [expand,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  change _ = sqrt 3*(x.2:ℝ)/2
  simp only [embed,u,Nat.cast_mul]
  field_simp

#print axioms center_in_window

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
