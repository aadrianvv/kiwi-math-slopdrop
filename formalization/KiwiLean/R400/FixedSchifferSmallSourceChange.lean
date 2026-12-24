import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A small global source correction leaves a sufficiently round disk

For a globally k-Lipschitz correction h, k<1, the actual map id+h
is a bijection by the contraction principle. If h(0)=0 its image
of |z|<R contains |w|<(1−k)R. Pulling the straightened competitor
back by this explicit rescaling costs only O(k) at the marks.
This is useful for a smooth small Beltrami approach: one does not
need to construct a source change preserving the circle exactly.
-/

namespace KiwiLean.R400.FixedSchifferSmallSourceChange

open Complex Set Metric Function
open scoped NNReal
noncomputable section

def bend (h : ℂ→ℂ) (z : ℂ) : ℂ := z+h z

private theorem contraction {h : ℂ→ℂ} {k : ℝ≥0} (hk : k<1)
    (lip : LipschitzWith k h) (w : ℂ) :
    ContractingWith k (fun z : ℂ => w-h z) := by
  refine ⟨hk,LipschitzWith.of_dist_le_mul (fun z u => ?_)⟩
  have swap : (w-h z)-(w-h u)=h u-h z := by ring
  rw [dist_eq_norm,swap,norm_sub_rev,← dist_eq_norm]
  exact lip.dist_le_mul z u

def unbend {h : ℂ→ℂ} {k : ℝ≥0} (hk : k<1) (lip : LipschitzWith k h) (w : ℂ) : ℂ :=
  ContractingWith.fixedPoint (fun z : ℂ => w-h z) (contraction hk lip w)

theorem bend_unbend {h : ℂ→ℂ} {k : ℝ≥0} (hk : k<1) (lip : LipschitzWith k h) (w : ℂ) :
    bend h (unbend hk lip w)=w := by
  have eq := (contraction hk lip w).fixedPoint_isFixedPt
  change w-h (unbend hk lip w)=unbend hk lip w at eq
  unfold bend
  linear_combination -eq

theorem bend_lower_distance {h : ℂ→ℂ} {k : ℝ≥0} (lip : LipschitzWith k h) (z u : ℂ) :
    (1-(k:ℝ))*dist z u ≤ dist (bend h z) (bend h u) := by
  have form : (bend h z-bend h u)-(h z-h u)=z-u := by unfold bend; ring
  have b := norm_sub_le (bend h z-bend h u) (h z-h u)
  rw [form,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm] at b
  nlinarith [lip.dist_le_mul z u]

theorem unbend_bend {h : ℂ→ℂ} {k : ℝ≥0} (hk : k<1) (lip : LipschitzWith k h) (z : ℂ) :
    unbend hk lip (bend h z)=z := by
  have L := bend_lower_distance lip (unbend hk lip (bend h z)) z
  rw [bend_unbend,dist_self] at L
  have pos : 0<1-(k:ℝ) := sub_pos.mpr (by exact_mod_cast hk)
  exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right L pos) dist_nonneg)

theorem unbend_lipschitz {h : ℂ→ℂ} {k : ℝ≥0} (hk : k<1) (lip : LipschitzWith k h) :
    LipschitzWith (⟨(1-(k:ℝ))⁻¹,inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hk.le))⟩)
      (unbend hk lip) := by
  apply LipschitzWith.of_dist_le_mul
  intro z u
  have pos : 0<1-(k:ℝ) := sub_pos.mpr (by exact_mod_cast hk)
  have L := bend_lower_distance lip (unbend hk lip z) (unbend hk lip u)
  rw [bend_unbend,bend_unbend] at L
  change dist (unbend hk lip z) (unbend hk lip u) ≤ (1-(k:ℝ))⁻¹*dist z u
  rw [mul_comm,← div_eq_mul_inv]
  exact (le_div_iff₀ pos).2 (by rwa [mul_comm])

theorem unbend_scaled_disk {h : ℂ→ℂ} {k : ℝ≥0} {R : ℝ} (hk : k<1)
    (lip : LipschitzWith k h) (h0 : h 0=0) :
    MapsTo (fun w : ℂ => unbend hk lip (((1-(k:ℝ):ℝ):ℂ)*w)) (ball 0 R) (ball 0 R) := by
  intro w hw
  let s : ℝ := 1-(k:ℝ)
  have pos : 0<s := sub_pos.mpr (by exact_mod_cast hk)
  have L := bend_lower_distance lip (unbend hk lip ((s:ℂ)*w)) 0
  have hBase : bend h 0=0 := by simp [bend,h0]
  rw [bend_unbend,hBase,dist_zero_right,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos pos] at L
  have normInput : ‖w‖<R := by simpa only [mem_ball,dist_zero_right] using hw
  have bound : ‖unbend hk lip ((s:ℂ)*w)‖<R :=
    lt_of_mul_lt_mul_left (L.trans_lt (mul_lt_mul_of_pos_left normInput pos)) pos.le
  simpa only [mem_ball,dist_zero_right] using bound

/-- Exact safe radius adjustment: for k≤1/2, the moved mark changes by
at most 4kR. Thus a quadratic Lipschitz correction costs only second order. -/
theorem rescaled_bend_mark_error {h : ℂ→ℂ} {k : ℝ≥0} {R : ℝ} (half : (k:ℝ)≤1/2)
    (lip : LipschitzWith k h) (h0 : h 0=0) {z : ℂ} (bounded : ‖z‖≤R) :
    ‖bend h z / ((1-(k:ℝ):ℝ):ℂ)-z‖ ≤ 4*(k:ℝ)*R := by
  let s : ℝ := 1-(k:ℝ)
  have pos : 0<s := by dsimp [s]; linarith
  have sNZ : (s:ℂ)≠0 := Complex.ofReal_ne_zero.2 pos.ne'
  have hk : 0≤(k:ℝ) := k.2
  have hBound := lip.dist_le_mul z 0
  rw [h0,dist_zero_right,dist_zero_right] at hBound
  change ‖bend h z / (s:ℂ)-z‖ ≤ _
  have form : bend h z / (s:ℂ)-z = (h z+(k:ℂ)*z)/(s:ℂ) := by
    unfold bend
    field_simp [sNZ]
    dsimp [s]
    push_cast
    ring
  have boundNum : ‖h z+(k:ℂ)*z‖≤2*(k:ℝ)*R := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h_cast : ‖(k:ℂ)‖=(k:ℝ) := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hk]
    rw [h_cast]
    nlinarith [mul_le_mul_of_nonneg_left bounded hk]
  rw [form,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
  apply (div_le_iff₀ pos).2
  refine boundNum.trans ?_
  have sHalf : 1/2≤s := by dsimp [s]; linarith
  have Rp : 0≤R := (norm_nonneg z).trans bounded
  have nonneg : 0≤4*(k:ℝ)*R := by positivity
  nlinarith [mul_le_mul_of_nonneg_left sHalf nonneg]

end
end KiwiLean.R400.FixedSchifferSmallSourceChange
