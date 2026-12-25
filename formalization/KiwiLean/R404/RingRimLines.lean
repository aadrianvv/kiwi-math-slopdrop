import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic
/-! # A finite set of boundary sentinels for macroscopic paths in a thin annulus
The sampling net is chosen at the macroscopic travel distance and stays fixed
while the boundary collar and lattice mesh tend to zero. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Complex
def axis (i:Bool) (z:ℂ) : ℝ := if i then z.re else z.im
theorem axis_cont (i:Bool) : Continuous (axis i) := by
  cases i
  · exact continuous_im
  exact continuous_re
theorem axis_bound (i:Bool) (z:ℂ) : |axis i z| ≤ ‖z‖ := by
  cases i
  · exact abs_im_le_norm _
  exact abs_re_le_norm _
theorem axis_lip (i:Bool) (x y:ℂ) : |axis i x-axis i y|≤dist x y := by
  cases i
  · change |x.im-y.im|≤dist x y
    rw [dist_eq_norm,←Complex.sub_im];exact abs_im_le_norm _
  change |x.re-y.re|≤dist x y
  rw [dist_eq_norm,←Complex.sub_re];exact abs_re_le_norm _
def sentinels (i:Bool) (t:ℝ) : Set ℂ := {z | ‖z‖=1 ∧ axis i z=t}
theorem sentinels_finite (i:Bool) (t:ℝ) : (sentinels i t).Finite := by
  classical
  rcases (sentinels i t).eq_empty_or_nonempty with empty|⟨a,ma⟩
  · rw [empty];exact finite_empty
  obtain ⟨an,at'⟩:=ma
  cases i
  · refine (toFinite ({a,⟨-a.re,a.im⟩} : Set ℂ)).subset ?_
    rintro z ⟨zn,zt⟩
    change z.im=t at zt
    change a.im=t at at'
    have im:=zt.trans at'.symm
    have sq:z.re^2=a.re^2 := by rw [←sq_norm_sub_sq_im,←sq_norm_sub_sq_im,zn,an,im]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with eq|neg
    · exact .inl (Complex.ext eq im)
    exact .inr (Complex.ext neg im)
  · refine (toFinite ({a,⟨a.re,-a.im⟩} : Set ℂ)).subset ?_
    rintro z ⟨zn,zt⟩
    change z.re=t at zt
    change a.re=t at at'
    have re:=zt.trans at'.symm
    have sq:z.im^2=a.im^2 := by rw [←sq_norm_sub_sq_re,←sq_norm_sub_sq_re,zn,an,re]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with eq|neg
    · exact .inl (Complex.ext re eq)
    exact .inr (Complex.ext re neg)

theorem macroscopic_midlines {b:ℝ} (bp:0<b) : ∃ T:Finset ℝ,∀x y:ℂ,‖x‖≤1 → ‖y‖≤1 → b≤dist x y →
    ∃ i:Bool,∃t∈T,(axis i x≤t ∧ t≤axis i y) ∨ (axis i y≤t ∧ t≤axis i x) := by
  classical
  obtain ⟨q,fin,cov⟩:=Metric.totallyBounded_iff.mp
    (isCompact_Icc (α:=ℝ) (a:=-1) (b:=1)).totallyBounded (b/8) (by linarith)
  refine ⟨fin.toFinset,?_⟩
  intro x y nx ny gap
  have axes: ∃i:Bool,b/2≤|axis i x-axis i y| := by
    have d:=Complex.norm_le_abs_re_add_abs_im (x-y)
    rw [Complex.sub_re,Complex.sub_im] at d
    rcases le_or_gt (b/2) |x.re-y.re| with h|h
    · exact ⟨true,h⟩
    exact ⟨false,by change b/2≤|x.im-y.im|;rw [dist_eq_norm] at gap;linarith only [d,h,gap]⟩
  obtain ⟨i,far⟩:=axes
  have bx:=abs_le.mp ((axis_bound i x).trans nx)
  have by':=abs_le.mp ((axis_bound i y).trans ny)
  let m:=(axis i x+axis i y)/2
  have mi:m∈Icc (-1:ℝ) 1:=⟨by dsimp [m];linarith only [bx.1,by'.1],by dsimp [m];linarith only [bx.2,by'.2]⟩
  obtain ⟨t,tq,near⟩:=mem_iUnion₂.mp (cov mi)
  have e:=abs_lt.mp (show |m-t|<b/8 from near)
  dsimp only [m] at e
  refine ⟨i,t,fin.mem_toFinset.mpr tq,?_⟩
  rcases le_total (axis i x) (axis i y) with l|l
  · rw [abs_of_nonpos (sub_nonpos.mpr l)] at far
    exact .inl ⟨by linarith only [e.1,e.2,far,bp],by linarith only [e.1,e.2,far,bp]⟩
  rw [abs_of_nonneg (sub_nonneg.mpr l)] at far
  exact .inr ⟨by linarith only [e.1,e.2,far,bp],by linarith only [e.1,e.2,far,bp]⟩

#print axioms sentinels_finite
#print axioms macroscopic_midlines
end KiwiLean.R404.RingTransfer
