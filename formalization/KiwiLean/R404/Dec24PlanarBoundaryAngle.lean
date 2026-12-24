import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Linarith
/-! An elementary source-topology bridge.  The image of an embedded disk
cannot have a supporting half-plane at its centre.  The obstruction uses
only covering homotopy for the complex exponential and the ordinary IVT
on the circle, not a quoted invariance-of-domain or Jordan theorem. -/
noncomputable section
namespace KiwiLean.R404.GPSBoundary
open Set Topology unitInterval
open scoped unitInterval

theorem antipodal_real_equal (f : C(Circle,ℝ)) : ∃ z, f z = f (-z) := by
  let g : Circle → ℝ := fun z => f (-z)
  have hc : Continuous g := f.continuous.comp continuous_neg
  rcases le_total (f 1) (f (-1)) with h|h
  · apply intermediate_value_univ₂ (a:=1) (b:= -1) f.continuous hc h
    simpa [g] using h
  · apply intermediate_value_univ₂ (a:= -1) (b:=1) f.continuous hc _ h
    simpa [g] using h

/-- A nonvanishing family cannot join a right-half-plane loop to an odd one. -/
theorem no_half_to_odd (H : C(I × Circle,ℂ)) (nz : ∀ a, H a ≠ 0)
    (half : ∀ z, 0 ≤ (H (0,z)).re) (odd : ∀ z, H (1,-z) = -H (1,z)) : False := by
  let A : C(I × Circle,{z:ℂ // z≠0}) := ⟨fun x=>⟨H x,nz x⟩,H.continuous.subtype_mk _⟩
  have slit (z : Circle) : H (0,z) ∈ Complex.slitPlane := by
    change 0 < (H (0,z)).re ∨ (H (0,z)).im ≠ 0
    by_cases h : (H (0,z)).im = 0
    · left; apply lt_of_le_of_ne (half z); intro eq
      exact nz (0,z) (Complex.ext eq.symm h)
    · exact Or.inr h
  let f : C(Circle,ℂ) := ⟨fun z=>(H (0,z)).log,continuous_iff_continuousAt.mpr (fun z=>
    (continuousAt_clog (slit z)).comp (f:=fun a:Circle=>H (0,a)) (x:=z) ((H.continuous.comp ((continuous_const (y:=(0:I))).prodMk continuous_id)).continuousAt))⟩
  have ini (z : Circle) : A (0,z) = ⟨Complex.exp (f z),Complex.exp_ne_zero _⟩ :=
    Subtype.ext (Complex.exp_log (nz (0,z))).symm
  let L := Complex.isCoveringMap_exp.liftHomotopy A f ini
  have lifted (a : I × Circle) : (L a).exp = H a :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts A f ini) a)
  let last : C(Circle,ℝ) := ⟨fun z=>(L (1,z)).im,Complex.continuous_im.comp (L.continuous.comp (continuous_const.prodMk continuous_id))⟩
  obtain ⟨z,imEq⟩ := antipodal_real_equal last
  have reEq : (L (1,z)).re = (L (1,-z)).re := by
    apply Real.exp_injective
    rw [←Complex.norm_exp,←Complex.norm_exp,lifted,lifted,odd,norm_neg]
  have same := congrArg Complex.exp (Complex.ext reEq imEq)
  rw [lifted,lifted,odd] at same
  exact nz _ (CharZero.eq_neg_self_iff.mp same)

abbrev UnitDisk := {z : ℂ // ‖z‖ ≤ 1}
def discBoundary (z : Circle) : UnitDisk := ⟨z.val,z.norm_coe.le⟩
def discInner (t : I) (z : Circle) : UnitDisk :=
  ⟨-((t:ℝ):ℂ) * z.val,by simp [Complex.norm_real,Real.norm_of_nonneg t.2.1,t.2.2]⟩
def discZero : UnitDisk := ⟨0,by simp⟩
theorem boundary_ne_inner (t : I) (z : Circle) : discBoundary z ≠ discInner t z := by
  intro eq
  have e := congrArg Subtype.val eq
  change z.val = -((t:ℝ):ℂ)*z.val at e
  have E := mul_right_cancel₀ z.coe_ne_zero (show (1:ℂ)*z.val = -((t:ℝ):ℂ)*z.val by simpa only [one_mul] using e)
  have re := congrArg Complex.re E
  simp only [Complex.one_re,Complex.neg_re,Complex.ofReal_re] at re
  linarith only [t.2.1,re]

/-- At the centre of an injectively mapped disk, the real coordinate
cannot attain a maximum, even a non-strict one. -/
theorem disc_no_max_re (f : C(UnitDisk,ℂ)) (inj : Function.Injective f) :
    ¬ (∀ z : Circle, (f (discBoundary z)).re ≤ (f discZero).re) := by
  intro h
  have cb : Continuous discBoundary := continuous_subtype_val.subtype_mk _
  have ci : Continuous (fun p : I × Circle => discInner p.1 p.2) := by
    apply Continuous.subtype_mk
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).neg.mul
      (continuous_subtype_val.comp continuous_snd)
  let H : C(I × Circle,ℂ) := ⟨fun p=>f (discInner p.1 p.2)-f (discBoundary p.2),
    (f.continuous.comp ci).sub (f.continuous.comp (cb.comp continuous_snd))⟩
  apply no_half_to_odd H
  · intro p z; exact boundary_ne_inner p.1 p.2 (inj (sub_eq_zero.mp z).symm)
  · intro z
    have e : discInner 0 z = discZero := Subtype.ext (by simp [discInner,discZero])
    change 0 ≤ (f (discInner 0 z) - f (discBoundary z)).re
    simpa [e,Complex.sub_re] using sub_nonneg.mpr (h z)
  · intro z
    have e (w:Circle) : discInner 1 w = discBoundary (-w) := Subtype.ext (by simp [discInner,discBoundary])
    change f (discInner 1 (-z))-f (discBoundary (-z)) = -(f (discInner 1 z)-f (discBoundary z))
    simp [e]
#print axioms disc_no_max_re
end KiwiLean.R404.GPSBoundary
