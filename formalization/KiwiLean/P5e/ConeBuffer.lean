import KiwiLean.P5e.ConeWord
import KiwiLean.P5e.ConeSteer

/-! Margins for general pointed cones. The choice of v fixes units:
the translate by v absorbs any perturbation of sup norm at most one. -/
namespace KiwiLean.P5e.KOrder
open Metric KiwiLean.P5d KiwiLean.P5e.Squash
noncomputable section

variable {d : ℕ} {K : Set (VectorD d)} {x y x' y' v e : VectorD d} {g r : ℝ}

def AdmitsUnit (K : Set (VectorD d)) (v : VectorD d) := closedBall v 1 ⊆ K

def Buffer (K : Set (VectorD d)) (v : VectorD d) (g : ℝ) (x y : VectorD d) :=
  y - x - g • v ∈ interior K

theorem admits_unit_scale (hk : Pointed K) (hv : v ∈ interior K) :
    ∃ a : ℝ, 1 ≤ a ∧ AdmitsUnit K (a • v) := by
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv)
  let a := max 1 (2/ρ)
  have ha : 1 ≤ a := le_max_left _ _
  have hp := zero_lt_one.trans_le ha
  have he : 2 ≤ a*ρ := (div_le_iff₀ hρ).mp (le_max_right _ _)
  refine ⟨a,ha,?_⟩
  intro z hz
  have hz' : a⁻¹ • z ∈ ball v ρ := by
    have hu : ‖z-a • v‖ ≤ 1 := by simpa only [mem_closedBall,dist_eq_norm] using hz
    rw [mem_ball,dist_eq_norm,
      show a⁻¹ • z - v = a⁻¹ • (z-a • v) by rw [smul_sub,inv_smul_smul₀ hp.ne'],
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_lt_iff₀ hp]
    linarith only [hu,he]
  simpa only [smul_inv_smul₀ hp.ne'] using hk.smul a hp.le _ (hball hz')

theorem perturb_mem (hk : Pointed K) (hv : AdmitsUnit K v) (he : ‖e‖ ≤ r) :
    r • v + e ∈ K := by
  rcases ((norm_nonneg e).trans he).eq_or_lt with h|h
  · subst r
    rw [zero_smul,zero_add,norm_le_zero_iff.mp he]
    exact hk.zero
  have hm : v + r⁻¹ • e ∈ K := by
    apply hv
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h,mul_one]
    exact he
  simpa only [smul_add,smul_inv_smul₀ h.ne'] using hk.smul r h.le _ hm

theorem Buffer.perturb (h : Buffer K v g x y) (hk : Pointed K) (hv : AdmitsUnit K v)
    (he : ‖(y'-y)-(x'-x)‖ ≤ g-r) : Buffer K v r x' y' := by
  have ht := hk.inner_add h (perturb_mem hk hv he)
  unfold Buffer
  rw [show y'-x'-r • v = (y-x-g • v) + ((g-r) • v + ((y'-y)-(x'-x))) by
    rw [sub_smul]; abel]
  exact ht

theorem Buffer.fill (h : Buffer K v (2*r) x y) (hk : Pointed K) (hv : AdmitsUnit K v)
    (hx : dist x' x < r) (hy : dist y' y < r) : Step (interior K) x' y' := by
  rw [dist_eq_norm] at hx hy
  have he : ‖(y'-y)-(x'-x)‖ ≤ 2*r-0 :=
    (norm_sub_le _ _).trans (by linarith only [hx,hy])
  simpa only [Buffer,zero_smul,sub_zero,Step] using h.perturb hk hv he

theorem Buffer.scale (h : Buffer K v g x y) (hk : Pointed K) (hr : 0 < r) :
    Buffer K v (r*g) (r • x) (r • y) := by
  unfold Buffer
  rw [← smul_sub,← smul_smul,← smul_sub]
  exact hk.inner_scale h hr

#print axioms admits_unit_scale
#print axioms Buffer.fill
#print axioms Buffer.scale
end
end KiwiLean.P5e.KOrder