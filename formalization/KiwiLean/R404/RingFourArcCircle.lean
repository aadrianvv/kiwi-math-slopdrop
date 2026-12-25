import KiwiLean.R404.RingFourArcPatch
import KiwiLean.R398.PeelChord
/-! # A four-mark disk filling, with literal angular traces on all four square edges -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Real KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary
def angMix (t a b : ℝ) := (1-t)*a+t*b
@[simp] theorem angMix_zero (a b : ℝ) : angMix 0 a b=a := by simp [angMix]
@[simp] theorem angMix_one (a b : ℝ) : angMix 1 a b=b := by simp [angMix]
theorem angMix_mem {t a b : ℝ} (t0 : 0≤t) (t1 : t≤1) (ab : a≤b) : angMix t a b ∈ Icc a b := by
  unfold angMix
  constructor
  · nlinarith only [mul_nonneg t0 (sub_nonneg.mpr ab)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr ab)]
theorem angMix_mem_rev {t a b : ℝ} (t0 : 0≤t) (t1 : t≤1) (ab : b≤a) : angMix t a b ∈ Icc b a := by
  unfold angMix
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr ab)]
  · nlinarith only [mul_nonneg t0 (sub_nonneg.mpr ab)]
def arc (a b : ℝ) (t : ℝ) := direction (angMix t a b)
theorem arc_cont (a b : ℝ) : Continuous (arc a b) := (continuous_circleMap 0 1).comp
  (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const))
def circlePatch (a b c : ℝ) := fun p => clipDisk (patch (arc a 0) (arc b c) (arc a b) (arc (2*π) c) p)
theorem circlePatch_cont (a b c : ℝ) : Continuous (circlePatch a b c) := clipDisk_continuous.comp
  (patch_continuous (arc_cont ..) (arc_cont ..) (arc_cont ..) (arc_cont ..))
theorem circlePatch_edges (a b c t : ℝ) :
    circlePatch a b c (0,t) = direction (angMix t a 0) ∧
    circlePatch a b c (1,t) = direction (angMix t b c) ∧
    circlePatch a b c (t,0) = direction (angMix t a b) ∧
    circlePatch a b c (t,1) = direction (angMix t (2*π) c) := by
  have circ : direction (2*π)=direction 0 := by simpa only [zero_add] using periodic (0:ℝ)
  obtain ⟨hl,hr,hb,ht⟩ := patch_edges (l:=arc a 0) (r:=arc b c) (b:=arc a b) (t:=arc (2*π) c)
    (by simp [arc]) (by simp [arc,circ]) (by simp [arc]) (by simp [arc]) t
  exact ⟨(congrArg clipDisk hl).trans (clipDisk_fixed (unit _).le),
    (congrArg clipDisk hr).trans (clipDisk_fixed (unit _).le),
    (congrArg clipDisk hb).trans (clipDisk_fixed (unit _).le),
    (congrArg clipDisk ht).trans (clipDisk_fixed (unit _).le)⟩
#print axioms circlePatch_edges
end KiwiLean.R404.RingTransfer
