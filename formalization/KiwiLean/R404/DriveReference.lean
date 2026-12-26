import KiwiLean.R404.DriveCot
import KiwiLean.R404.DriveODE

/-! A deterministic comparison process for the angular equation.
The driving path need only be continuous, since the drift integral
is the unknown in the initial value problem. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open scoped NNReal

def Reference (d T : ℝ) (a f : ℝ → ℝ) :=
  f 0 = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt f (angular d (a t + f t)) (Icc 0 T) t

variable {d T : ℝ} {a f : ℝ → ℝ}

theorem reference_exists (dp : 0 < d) (ds : d ≤ π) (tp : 0 ≤ T)
    (ca : ContinuousOn a (Icc 0 T)) : ∃ f, Reference d T a f := by
  let g := fun t x => angular d (a t + x)
  let L : ℝ≥0 := ⟨π/d,by positivity⟩
  let K : ℝ≥0 := ⟨π^2/d^2,by positivity⟩
  let start : Icc (0:ℝ) T := ⟨0,le_rfl,tp⟩
  let b : ℝ≥0 := ⟨(π/d)*T,by positivity⟩
  have lip : LipschitzWith K (angular d) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq,Real.dist_eq]
    exact angular_lip dp ds x y
  have ok : IsPicardLindelof g start 0 b 0 L K := by
    constructor
    · intro t _
      apply LipschitzOnWith.of_dist_le_mul
      intro x _ y _
      exact (lip.dist_le_mul (a t + x) (a t + y)).trans (by rw [dist_add_left])
    · exact fun _ _ => lip.continuous.comp_continuousOn (ca.add continuousOn_const)
    · intro t _ x _
      rw [Real.norm_eq_abs]
      exact angular_bound dp ds _
    change π/d*max (T-0) (0-0) ≤ π/d*T-((0:ℝ≥0):ℝ)
    simp [tp]
  obtain ⟨x,xt,der⟩ := ok.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨x,xt,der⟩

namespace Reference
variable (h : Reference d T a f)
include h

theorem continuous : ContinuousOn f (Icc 0 T) :=
  fun _ hx => (h.2 _ hx).continuousWithinAt

theorem secant {s t : ℝ} (sp : 0 ≤ s) (st : s < t) (tt : t ≤ T) :
    ∃ c ∈ Ioo s t, f t - f s = angular d (a c + f c) * (t-s) := by
  have der (x : ℝ) (hx : x ∈ Ioo s t) : HasDerivAt f (angular d (a x + f x)) x :=
    (h.2 x ⟨sp.trans hx.1.le,hx.2.le.trans tt⟩).hasDerivAt
      (Icc_mem_nhds (sp.trans_lt hx.1) (hx.2.trans_le tt))
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope f _ st
    (h.continuous.mono (Icc_subset_Icc sp tt)) der
  exact ⟨c,hc,((eq_div_iff (sub_pos.mpr st).ne').mp e).symm⟩

theorem bound (dp : 0 < d) (ds : d ≤ π) {s t : ℝ} (sp : 0 ≤ s)
    (st : s ≤ t) (tt : t ≤ T) : |f t - f s| ≤ π/d*(t-s) := by
  rcases st.eq_or_lt with rfl|lt
  · simp
  obtain ⟨c,_,e⟩ := h.secant sp lt tt
  rw [e,abs_mul,abs_of_pos (sub_pos.mpr lt)]
  exact mul_le_mul_of_nonneg_right (angular_bound dp ds _) (sub_nonneg.mpr lt.le)

end Reference
#print axioms reference_exists

end
end KiwiLean.R404.Triangular.Drive
