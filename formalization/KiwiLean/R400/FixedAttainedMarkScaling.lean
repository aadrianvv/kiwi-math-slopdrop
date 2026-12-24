import KiwiLean.R400.FixedMarkedFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The limit factors give exact marks, and distinct marks permit renormalization

No minimum or compactness is used here. A factorization with analytic
units places a simple zero and two 1-points with the correct orders.
If those two points are distinct, the data are exactly MarkedData.
Positive dilation transports these data to the actual enlarged disk.
-/

namespace KiwiLean.R400.FixedAttainedMarkScaling

open Complex Set Metric Filter
open scoped Topology
open FixedMarkedFactorization

private theorem norm_le_one_in_large_disk {R : ℝ} {z : ℂ} (large : 39<R) (hz : ‖z‖≤1) :
    z∈ball (0:ℂ) R := mem_ball.mpr (by rw [dist_zero_right]; linarith)

theorem factored_distinct_marked_data {R : ℝ} {f U V : ℂ→ℂ} {a b c : ℂ}
    (large : 39<R) (analytic : AnalyticOnNhd ℂ f (ball (0:ℂ) R))
    (aBound : ‖a‖≤1) (bBound : ‖b‖≤1) (cBound : ‖c‖≤1)
    (factors : SeparatedFactors R f a b c U V) (bc : b≠c) :
    MarkedData R f a b c := by
  have aIn := norm_le_one_in_large_disk large aBound
  have bIn := norm_le_one_in_large_disk large bBound
  have cIn := norm_le_one_in_large_disk large cBound
  have av : f a=0 := by rw [factors.atZero a aIn,sub_self,zero_mul]
  have bv : f b=1 := sub_eq_zero.mp (by rw [factors.atOne b bIn,sub_self,zero_mul,zero_mul])
  have cv : f c=1 := sub_eq_zero.mp (by rw [factors.atOne c cIn,sub_self,mul_zero,zero_mul])
  have zero (z : ℂ) (hz : z∈ball (0:ℂ) R) : f z=0 ↔ z=a := by
    rw [factors.atZero z hz,mul_eq_zero,sub_eq_zero]
    exact or_iff_left (factors.UNotZero z hz)
  have one (z : ℂ) (hz : z∈ball (0:ℂ) R) : f z=1 ↔ z=b ∨ z=c := by
    rw [← sub_eq_zero,factors.atOne z hz,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero]
    exact or_iff_left (factors.VNotZero z hz)
  have first : deriv f a=U a := by
    have eq : f =ᶠ[nhds a] (fun z => (z-a)*U z) := by
      filter_upwards [isOpen_ball.mem_nhds aIn] with z hz
      exact factors.atZero z hz
    rw [eq.deriv_eq]
    have d := ((hasDerivAt_id a).sub_const a).mul ((factors.UAnalytic a aIn).differentiableAt.hasDerivAt)
    change HasDerivAt (fun z => (z-a)*U z) _ a at d
    rw [d.deriv]
    simp
  have other (z : ℂ) (hz : z∈ball (0:ℂ) R) :
      deriv f z=((z-c)+(z-b))*V z+(z-b)*(z-c)*deriv V z := by
    have eq : f =ᶠ[nhds z] (fun w => 1+(w-b)*(w-c)*V w) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have h := factors.atOne w hw
      linear_combination h
    rw [eq.deriv_eq]
    have d := ((((hasDerivAt_id z).sub_const b).mul
      ((hasDerivAt_id z).sub_const c)).mul ((factors.VAnalytic z hz).differentiableAt.hasDerivAt)).const_add 1
    change HasDerivAt (fun w => 1+(w-b)*(w-c)*V w) _ z at d
    rw [d.deriv]
    simp only [id_eq,Pi.mul_apply]
    ring
  refine ⟨large,analytic,aBound,bBound,cBound,?_,?_,bc,zero,one,?_,?_,?_⟩
  · intro e
    rw [e,bv] at av
    exact one_ne_zero av
  · intro e
    rw [e,cv] at av
    exact one_ne_zero av
  · rw [first]
    exact factors.UNotZero a aIn
  · rw [other b bIn]
    simp only [sub_self,add_zero,zero_mul,add_zero]
    exact mul_ne_zero (sub_ne_zero.mpr bc) (factors.VNotZero b bIn)
  · rw [other c cIn]
    simp only [sub_self,zero_add,mul_zero,zero_mul,add_zero]
    exact mul_ne_zero (sub_ne_zero.mpr bc.symm) (factors.VNotZero c cIn)

theorem scale_marked_domain {R d : ℝ} {f : ℂ→ℂ} {a b c : ℂ} (Lp : 0<d)
    (large : 39<R/d) (marks : MarkedData R f a b c)
    (aBound : ‖a‖≤d) (bBound : ‖b‖≤d) (cBound : ‖c‖≤d) :
    MarkedData (R/d) (fun z => f ((d:ℂ)*z))
      (a/(d:ℂ)) (b/(d:ℂ)) (c/(d:ℂ)) := by
  have nz : (d:ℂ)≠0 := ofReal_ne_zero.mpr Lp.ne'
  have recover (z : ℂ) : (d:ℂ)*(z/(d:ℂ))=z := by field_simp [nz]
  have normL : ‖(d:ℂ)‖=d := by rw [norm_real,Real.norm_eq_abs,abs_of_pos Lp]
  have newBound (z : ℂ) (h : ‖z‖≤d) : ‖z/(d:ℂ)‖≤1 := by
    rw [norm_div,normL]
    exact (div_le_one Lp).2 h
  have mapDisk (z : ℂ) (hz : z∈ball (0:ℂ) (R/d)) : (d:ℂ)*z∈ball (0:ℂ) R := by
    rw [mem_ball,dist_zero_right,norm_mul,normL]
    have less : ‖z‖<R/d := by simpa only [mem_ball,dist_zero_right] using hz
    exact (mul_comm d ‖z‖).trans_lt ((lt_div_iff₀ Lp).1 less)
  have preimage (z p : ℂ) : (d:ℂ)*z=p ↔ z=p/(d:ℂ) := by
    rw [eq_div_iff nz,mul_comm z]
  have dAt (z : ℂ) (hz : z∈ball (0:ℂ) R) :
      deriv (fun w => f ((d:ℂ)*w)) (z/(d:ℂ))=deriv f z*(d:ℂ) := by
    have h : HasDerivAt f (deriv f z) ((d:ℂ)*(z/(d:ℂ))) := by
      rw [recover]
      exact (marks.analytic z hz).differentiableAt.hasDerivAt
    simpa only [Function.comp_def,mul_one] using
      (h.comp (z/(d:ℂ)) ((hasDerivAt_id (z/(d:ℂ))).const_mul (d:ℂ))).deriv
  refine ⟨large,?_,newBound a aBound,newBound b bBound,newBound c cBound,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    exact (marks.analytic _ (mapDisk z hz)).comp (analyticAt_const.mul analyticAt_id)
  · intro e
    exact marks.ab ((recover a).symm.trans ((congrArg ((d:ℂ)*·) e).trans (recover b)))
  · intro e
    exact marks.ac ((recover a).symm.trans ((congrArg ((d:ℂ)*·) e).trans (recover c)))
  · intro e
    exact marks.bc ((recover b).symm.trans ((congrArg ((d:ℂ)*·) e).trans (recover c)))
  · intro z hz
    exact (marks.zeros _ (mapDisk z hz)).trans (preimage z a)
  · intro z hz
    exact (marks.ones _ (mapDisk z hz)).trans ((preimage z b).or (preimage z c))
  · rw [dAt a (norm_le_one_in_large_disk marks.radius marks.markA)]
    exact mul_ne_zero marks.simpleA nz
  · rw [dAt b (norm_le_one_in_large_disk marks.radius marks.markB)]
    exact mul_ne_zero marks.simpleB nz
  · rw [dAt c (norm_le_one_in_large_disk marks.radius marks.markC)]
    exact mul_ne_zero marks.simpleC nz

end KiwiLean.R400.FixedAttainedMarkScaling
