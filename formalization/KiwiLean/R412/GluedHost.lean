import KiwiLean.R412.GluedMetric

/-!
# R412: the intrinsic interval target is a Host

Clamp the global clocks outside their individual intervals.
Inside, the journey infimum gives the path metric and the
all-edges version of the short-link test supplies the exit bound.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E Y : Type*}

namespace Diagram

namespace Glued

def clamp (w t : ℝ) := max (min t w) 0

theorem clamp_mem {w : ℝ} (hw : 0 ≤ w) (t : ℝ) : clamp w t ∈ Set.Icc 0 w :=
  ⟨le_max_right ..,max_le (min_le_right ..) hw⟩

theorem clamp_id {w t : ℝ} (ht : t ∈ Set.Icc 0 w) : clamp w t = t := by
  rw [clamp,min_eq_left ht.2,max_eq_left ht.1]

theorem clamp_lip (w s t : ℝ) : |clamp w s - clamp w t| ≤ |s-t| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max ..).trans ?_)
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _)]

variable {H : Diagram V E} {w : E → ℝ} {P : E → ℝ → Y} {p : V → Y}
  (A : H.Glued w P p)

include A

theorem exit [Fintype E] {e f : E} {s t : ℝ}
    (hs : s ∈ Set.Icc 0 (w e)) (ht : t ∈ Set.Icc 0 (w f)) :
    min (min s (w e-s)) |s-t| ≤ gauge w P (P e s) (P f t) := by
  apply A.lower
  intro d hd
  exact (A.aligned.journey A.cover hd (S := univ)
    (fun k hk => (hk (mem_univ k)).elim) hs ht rfl rfl).exit

variable [Fintype E]

def chart : @Host Y E A.metric := by
  let _ := A.metric
  refine ⟨w,fun e s => P e (clamp (w e) s),?_,?_,?_⟩
  · intro e
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro s t
    rw [NNReal.coe_one,one_mul,Real.dist_eq]
    exact (paid (P := P) (.step e _ _ (clamp_mem (A.positive _).le s)
      (clamp_mem (A.positive _).le t))).trans (clamp_lip _ _ _)
  · intro y
    obtain ⟨e,s,hs,rfl⟩ := A.cover y
    exact ⟨_,_,hs,by rw [clamp_id hs]⟩
  intro e s hs f t ht
  rw [clamp_id hs,clamp_id ht]
  exact A.exit hs ht

theorem chart_pos {e : E} {s : ℝ} (hs : s ∈ Set.Icc 0 (w e)) :
    (let _ := A.metric; A.chart.atPos e s = P e s) :=
  congrArg (P e) (clamp_id hs)

theorem chart_path {x y : Y} {a : ℝ} (h : Journey w P x y a) :
    (let _ := A.metric; Journey w A.chart.atPos x y a) := by
  let _ := A.metric
  induction h with
  | stay => exact .stay _
  | step e s t hs ht =>
    rw [← A.chart_pos hs,← A.chart_pos ht]
    exact .step e _ _ hs ht
  | join _ _ ih ih' => exact .join ih ih'

theorem intrinsic : (let _ := A.metric; H.Intrinsic A.chart p) := by
  let _ := A.metric
  refine ⟨⟨fun e => (A.positive e).le,fun e => ?_,fun e => ?_⟩,A.positive,?_,?_⟩
  · exact (A.chart_pos ⟨le_rfl,(A.positive e).le⟩).trans (A.start e)
  · exact (A.chart_pos ⟨(A.positive e).le,le_rfl⟩).trans (A.finish e)
  · intro e s hs f t ht h₁
    exact A.aligned _ _ hs _ _ ht ((A.chart_pos hs).symm.trans (h₁.trans (A.chart_pos ht)))
  intro y z r hr
  obtain ⟨a,ha,h'⟩ := A.approx (x := y) (y := z) hr
  exact ⟨a,ha,A.chart_path h'⟩

end Glued
end Diagram
end KiwiLean.R412.Routing
