import KiwiLean.R404.Dec23GPSIndependentPhysicalClocks
import KiwiLean.R404.Dec23GPSUnstablePivot

/-! A single thresholded field dominates changes over both signed time
directions, with the original strict-versus-nonstrict boundary convention.
The truncated coloring agrees with the full one at every initially
retained site and equals the initial color elsewhere. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSMarks GPSCutoff

private theorem activated_mono_local {r t u : ℝ} (hr : 0≤r) (ht : 0≤t) (hu : 0≤u) (h : t≤u) :
    activatedBias r t hr ht≤activatedBias r u hr hu := by
  change 1-Real.exp (-(r*t))≤1-Real.exp (-(r*u))
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h hr))) _

def markFrame (q : Bias) (m : Marks) : Config × Config :=
  ((splitField m).1,configuration q (splitField m).2)

theorem frame_preserving (q : Bias) : MeasurePreserving (markFrame q) markLaw ((siteLaw half).prod (siteLaw q)) :=
  ((MeasurePreserving.id (siteLaw half)).prod (measurePreserving_configuration q)).comp physical_split_field

def signedCut (r : ℝ) (hr : 0≤r) (keep : Config → Set Site) (m : Marks) (t : ℝ) (i : Site) :=
  if i∈keep (splitField m).1 then process r hr m t i else (splitField m).1 i

theorem signed_window_allowed {r T : ℝ} (hr : 0≤r) (hT : 0≤T) (keep : Config → Set Site)
    (m : Marks) {t : ℝ} (ht : t∈Icc (-T) T) :
    let D := markFrame (activatedBias r T hr hT) m
    allowed D.1 D.2 (process r hr m t) ∧ allowed D.1 D.2 (signedCut r hr keep m t) ∧
      EqOn (process r hr m t) (signedCut r hr keep m t) (keep D.1) := by
  let q := activatedBias r T hr hT
  let w := (splitField m).1
  let u := (splitField m).2
  have H : allowed w (configuration q u) (process r hr m t) := by
    intro i ne
    change decide (u i ≤ q)=true
    apply decide_eq_true
    by_contra! notactive
    apply ne
    rw [process_from_split]
    by_cases h : t<0
    · let b := activatedBias r (-t) hr (neg_nonneg.mpr h.le)
      have bq : b≤q := activated_mono_local hr (neg_nonneg.mpr h.le) hT (by linarith only [ht.1])
      have stay : b ≤ u i := bq.trans notactive.le
      simp only [signedStep,dite_eq_left h,show activatedBias r (-t) hr (by linarith)≤(splitField m).2 i from stay,
        decide_true,Bool.and_true,w]
    · have hp := not_lt.mp h
      have bq := activated_mono_local hr hp hT ht.2
      have n : ¬(splitField m).2 i ≤ activatedBias r t hr hp := not_le.mpr (bq.trans_lt notactive)
      simp only [signedStep,dite_eq_right h,threshold,n,decide_false,Bool.or_false,w]
  change allowed w (configuration q u) (process r hr m t) ∧ allowed w (configuration q u) (signedCut r hr keep m t) ∧
    EqOn (process r hr m t) (signedCut r hr keep m t) (keep w)
  refine ⟨H,fun i diff => ?_,fun i h => ?_⟩
  · by_cases kept : i∈keep w
    · exact H i (fun e => diff (by change (if i∈keep w then _ else _) = w i; rwa [ite_eq_left kept]))
    · exact (diff (by change (if i∈keep w then _ else _) = w i; rw [ite_eq_right kept])).elim
  · change process r hr m t i = (if i∈keep w then _ else _)
    rw [ite_eq_left h]

#print axioms frame_preserving
#print axioms signed_window_allowed
end KiwiLean.R404.Triangular.GPSPlane
