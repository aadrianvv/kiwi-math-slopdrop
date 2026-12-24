import KiwiLean.R400.FixedCountAnalyticLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Analytic mark factors and their reciprocals are locally bounded

On each comparison circle the original values stay in one compact
set omitting both 0 and 1. The polynomial factors have explicit
upper and lower norm bounds there. Quotient estimates and the
maximum principle then bound the analytic factors and also their
reciprocals throughout every smaller closed disk. This is the
nonvanishing mechanism for the limit, not an invocation of Hurwitz.
-/

namespace KiwiLean.R400.FixedCountUnitBounds

open Complex Set Metric Filter
open scoped Topology
open FixedMarkedFactorization FixedCountContourBound

noncomputable section

private theorem compact_four_norm_bounds {B : Set ℂ} (bc : IsCompact B)
    (avoid : ∀ w∈B, w≠0 ∧ w≠1) :
    ∃ M : ℝ, 0≤M ∧ ∀ w∈B, ‖w‖≤M ∧ ‖w-1‖≤M ∧ ‖w⁻¹‖≤M ∧ ‖(w-1)⁻¹‖≤M := by
  let size := fun w : ℂ => max ‖w‖ (max ‖w-1‖ (max ‖w⁻¹‖ ‖(w-1)⁻¹‖))
  have c0 : ContinuousOn (fun w : ℂ => w⁻¹) B := continuousOn_id.inv₀ (fun w hw => (avoid w hw).1)
  have c1 : ContinuousOn (fun w : ℂ => (w-1)⁻¹) B :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun w hw => sub_ne_zero.mpr (avoid w hw).2)
  have cs : ContinuousOn size B := continuousOn_id.norm.sup'
    ((continuousOn_id.sub continuousOn_const).norm.sup' (c0.norm.sup' c1.norm))
  obtain ⟨M,hM⟩ := (bc.image_of_continuousOn cs).isBounded.exists_norm_le
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro w hw
  have val : size w≤max M 0 := (le_abs_self _).trans
    ((by simpa only [Real.norm_eq_abs] using hM _ ⟨w,hw,rfl⟩ : |size w|≤M).trans (le_max_left _ _))
  exact ⟨(le_max_left _ _).trans val,(le_max_left _ _).trans ((le_max_right _ _).trans val),
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans val)),
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans val))⟩

private theorem mark_distance_bounds {s : ℝ} {z x : ℂ} (circle : ‖z‖=s) (mark : ‖x‖≤1) :
    s-1≤‖z-x‖ ∧ ‖z-x‖≤s+1 := by
  have tri := norm_add_le (z-x) x
  rw [sub_add_cancel,circle] at tri
  refine ⟨by linarith,?_⟩
  exact (norm_sub_le z x).trans (by rw [circle]; linarith)

private theorem factor_norm_bounds {f P u : ℂ} {lo hi M : ℝ} (a : f=P*u) (fnz : f≠0) (lop : 0<lo)
    (lb : lo≤‖P‖) (ub : ‖P‖≤hi) (b : ‖f‖≤M) (bi : ‖f⁻¹‖≤M) :
    ‖u‖≤M/lo ∧ ‖u⁻¹‖≤hi*M := by
  have pnz : P≠0 := norm_pos_iff.mp (lop.trans_le lb)
  have unz : u≠0 := right_ne_zero_of_mul (a ▸ fnz)
  constructor
  · have normEq : ‖f‖=‖P‖*‖u‖ := by rw [a,norm_mul]
    apply (le_div_iff₀ lop).2
    have h := mul_le_mul_of_nonneg_right lb (norm_nonneg u)
    rw [mul_comm lo] at h
    exact h.trans (normEq ▸ b)
  · have q : u⁻¹=P*f⁻¹ := by
      rw [a,mul_inv_rev,← mul_assoc,mul_comm P,mul_assoc,mul_inv_cancel₀ pnz,mul_one]
    rw [q,norm_mul]
    exact mul_le_mul ub bi (norm_nonneg _) ((norm_nonneg _).trans ub)

private theorem disk_bound_from_sphere {R s r M : ℝ} {U : ℂ→ℂ}
    (s₀ : 0<s) (sR : s<R) (rs : r≤s) (analytic : AnalyticOnNhd ℂ U (ball (0:ℂ) R))
    (bound : ∀ z, ‖z‖=s → ‖U z‖≤M) :
    ∀ z∈closedBall (0:ℂ) r, ‖U z‖≤M := by
  intro z hz
  have D : closure (ball (0:ℂ) s) ⊆ ball 0 R := by
    rw [closure_ball _ s₀.ne']
    exact fun w hw => mem_ball.mpr ((mem_closedBall.mp hw).trans_lt sR)
  have dif : DiffContOnCl ℂ U (ball (0:ℂ) s) :=
    (analytic.differentiableOn.mono D).diffContOnCl
  have zIn : z∈closure (ball (0:ℂ) s) := by
    rw [closure_ball _ s₀.ne']
    exact closedBall_subset_closedBall rs hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball dif _ zIn
  intro w hw
  rw [frontier_ball _ s₀.ne',mem_sphere,dist_zero_right] at hw
  exact bound w hw

theorem uniform_fixed_count_unit_factors_bound {R r : ℝ}
    (large : 39<R) (rp : 0<r) (rR : r<R) :
    ∃ M : ℝ, 0≤M ∧ ∀ {f U V : ℂ→ℂ} {a b c : ℂ}, MarkedData R f a b c →
      SeparatedFactors R f a b c U V → ∀ z∈closedBall (0:ℂ) r,
        ‖U z‖≤M ∧ ‖V z‖≤M ∧ ‖(U z)⁻¹‖≤M ∧ ‖(V z)⁻¹‖≤M := by
  let s := (max r 1+R)/2
  have top : max r 1<R := max_lt rR (by linarith)
  have rs : r<s := by dsimp [s]; linarith [le_max_left r 1]
  have oneS : 1<s := by dsimp [s]; linarith [le_max_right r 1]
  have sp := rp.trans rs
  have sR : s<R := by dsimp [s]; linarith
  obtain ⟨B,bc,avoid,contains⟩ := fixed_count_contour_lands_in_puncture_free_compact large oneS sR
  obtain ⟨M,Mnon,allBounds⟩ := compact_four_norm_bounds bc avoid
  let lo := s-1
  let hi := s+1
  let C := max (M/lo) (max (M/lo^2) (max (hi*M) (hi^2*M)))
  have lop : 0<lo := sub_pos.mpr oneS
  refine ⟨C,(div_nonneg Mnon lop.le).trans (le_max_left _ _),?_⟩
  intro f U V a b c marks factors
  have contour (z : ℂ) (hz : ‖z‖=s) :
      ‖U z‖≤C ∧ ‖V z‖≤C ∧ ‖(U z)⁻¹‖≤C ∧ ‖(V z)⁻¹‖≤C := by
    have zD : z∈ball (0:ℂ) R := by rw [mem_ball,dist_zero_right,hz]; exact sR
    have seen := contains marks z hz
    obtain ⟨F0,F1,I0,I1⟩ := allBounds _ seen
    have ba := mark_distance_bounds hz marks.markA
    have bb := mark_distance_bounds hz marks.markB
    have bc := mark_distance_bounds hz marks.markC
    have bprod₀ : lo^2≤‖(z-b)*(z-c)‖ := by
      rw [norm_mul,pow_two]
      exact mul_le_mul bb.1 bc.1 lop.le (norm_nonneg _)
    have bprod₁ : ‖(z-b)*(z-c)‖≤hi^2 := by
      rw [norm_mul,pow_two]
      exact mul_le_mul bb.2 bc.2 (norm_nonneg _) ((norm_nonneg _).trans bb.2)
    obtain ⟨u,iu⟩ := factor_norm_bounds (factors.atZero z zD) (avoid _ seen).1 lop ba.1 ba.2 F0 I0
    obtain ⟨v,iv⟩ := factor_norm_bounds (factors.atOne z zD) (sub_ne_zero.mpr (avoid _ seen).2)
      (sq_pos_of_pos lop) bprod₀ bprod₁ F1 I1
    exact ⟨u.trans (le_max_left _ _),v.trans ((le_max_left _ _).trans (le_max_right _ _)),
      iu.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      iv.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  have iU : AnalyticOnNhd ℂ (fun z => (U z)⁻¹) (ball (0:ℂ) R) :=
    fun z hz => (factors.UAnalytic z hz).inv (factors.UNotZero z hz)
  have iV : AnalyticOnNhd ℂ (fun z => (V z)⁻¹) (ball (0:ℂ) R) :=
    fun z hz => (factors.VAnalytic z hz).inv (factors.VNotZero z hz)
  intro z hz
  exact ⟨disk_bound_from_sphere sp sR rs.le factors.UAnalytic (fun w hw => (contour w hw).1) z hz,
    disk_bound_from_sphere sp sR rs.le factors.VAnalytic (fun w hw => (contour w hw).2.1) z hz,
    disk_bound_from_sphere sp sR rs.le iU (fun w hw => (contour w hw).2.2.1) z hz,
    disk_bound_from_sphere sp sR rs.le iV (fun w hw => (contour w hw).2.2.2) z hz⟩

end
end KiwiLean.R400.FixedCountUnitBounds
