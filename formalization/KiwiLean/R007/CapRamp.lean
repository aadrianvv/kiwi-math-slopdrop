import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
/-! Raw Brownian interval indicators can be recovered from continuous local
tests. These explicit ramps give the interior approximation, with boundary
error supported on two strips of total length at most twice the mesh. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real
open scoped ENNReal

def capRamp (l r h x:ℝ):ℝ:=max 0 (min 1 (min ((x-l)/h) ((r-x)/h)))

theorem cap_ramp_bounds (l r h x:ℝ):0≤capRamp l r h x ∧ capRamp l r h x≤1:=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem cap_ramp_lipschitz (l r:ℝ) {h:ℝ} (hh:0<h) (x y:ℝ):
    |capRamp l r h x-capRamp l r h y|≤(1/h)*|x-y|:=by
  let L:=fun z:ℝ=>(z-l)/h;let R:=fun z:ℝ=>(r-z)/h
  have a:|L x-L y|=(1/h)*|x-y|:=by
    simp only [L,←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hh];ring
  have b:|R x-R y|=(1/h)*|x-y|:=by
    have e:(r-x)-(r-y)=-(x-y):=by ring
    simp only [R,←sub_div,e,abs_div,abs_neg,abs_of_pos hh];ring
  have c:=abs_min_sub_min_le_max (L x) (R x) (L y) (R y)
  rw [a,b,max_self] at c
  have d:=abs_min_sub_min_le_max (1:ℝ) (min (L x) (R x)) 1 (min (L y) (R y))
  simp only [sub_self,abs_zero,max_eq_right (abs_nonneg (min (L x) (R x)-min (L y) (R y)))] at d
  have e:=abs_max_sub_max_le_max (0:ℝ) (min 1 (min (L x) (R x))) 0 (min 1 (min (L y) (R y)))
  simp only [sub_self,abs_zero,max_eq_right (abs_nonneg (min 1 (min (L x) (R x))-min 1 (min (L y) (R y))))] at e
  exact e.trans (d.trans c)

theorem cap_ramp_off (l r:ℝ) {h:ℝ} (hh:0<h) {x:ℝ} (nx:x∉Icc l r):capRamp l r h x=0:=by
  apply max_eq_left
  apply (min_le_right _ _).trans
  rcases not_and_or.mp nx with a|b
  · exact (min_le_left ..).trans (div_nonpos_of_nonpos_of_nonneg (by linarith [lt_of_not_ge a]) hh.le)
  · exact (min_le_right ..).trans (div_nonpos_of_nonpos_of_nonneg (by linarith [lt_of_not_ge b]) hh.le)

theorem cap_ramp_on (l r:ℝ) {h:ℝ} (hh:0<h) {x:ℝ} (x1:l+h≤x) (x2:x≤r-h):capRamp l r h x=1:=by
  have e:1≤(x-l)/h:=(le_div_iff₀ hh).2 (by linarith)
  have f:1≤(r-x)/h:=(le_div_iff₀ hh).2 (by linarith)
  simp only [capRamp,min_eq_left (le_min e f),max_eq_right zero_le_one]

theorem cap_ramp_point_error (l r:ℝ) {h:ℝ} (hh:0<h) (x:ℝ):
    |capRamp l r h x-(Icc l r).indicator (fun _=>1) x|≤
      (Icc l (l+h)∪Icc (r-h) r).indicator (fun _=>1) x:=by
  obtain ⟨a,b⟩:=cap_ramp_bounds l r h x
  by_cases inFull:x∈Icc l r
  · rw [indicator_of_mem inFull]
    by_cases inStrip:x∈Icc l (l+h)∪Icc (r-h) r
    · rw [indicator_of_mem inStrip,abs_of_nonpos (by linarith : capRamp l r h x-1≤0)];linarith
    · have low:l+h≤x:=by by_contra! p;exact inStrip (Or.inl ⟨inFull.1,p.le⟩)
      have high:x≤r-h:=by by_contra! p;exact inStrip (Or.inr ⟨p.le,inFull.2⟩)
      rw [indicator_of_notMem inStrip,cap_ramp_on l r hh low high,sub_self,abs_zero]
  · rw [indicator_of_notMem inFull,cap_ramp_off l r hh inFull,sub_self,abs_zero]
    exact indicator_nonneg (fun _ _=>zero_le_one) x
#print axioms cap_ramp_lipschitz
#print axioms cap_ramp_point_error
end KiwiLean.R007.Gaussian
