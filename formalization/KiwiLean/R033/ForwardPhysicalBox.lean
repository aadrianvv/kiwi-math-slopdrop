import KiwiLean.R033.ForwardPairBox
import KiwiLean.R033.ZeroInitialMark

/-! Pull back the common prefix box to the original coupled signs. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM

theorem forward_physical_box (F : FBM.{0} (1/2)) (U : Measure (DyadicWorld F))
    [IsProbabilityMeasure U]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) U)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) U (F.μ.prod F.μ))
    {J D : ℝ} (jp : 0 ≤ J) (dp : 0 ≤ D) :
    ∃ r : ℝ, 0 < r ∧ ∀ {k : ℕ}, 0 < k →
    ∀ f : ℝ → ℝ, Continuous f → (∀ t, 0 ≤ f t) →
    ∃ E W : Set (DyadicWorld F), MeasurableSet E ∧ MeasurableSet W ∧
      0 < U.real W ∧ r * U.real W ≤ U.real E ∧
      ∀ y : Bool → ℝ → ℝ, (∀ sg, goodSuffix (log 2) (cutClock k) J D (1/2) f (y sg)) →
        E ⊆ {w | ∀ sg t, log 2 ≤ t → wallRead F (firstDyadSite k) sg w t + y sg t ≤ f t} ∧
        {w | ∀ sg, ∀ t ∈ Icc (log 2) (cutClock k),
          wallRead F (firstDyadSite k) sg w t + y sg t ≤ f t} ⊆ W := by
  obtain ⟨r,rp,pack⟩ := forward_pair_box F jp dp
  refine ⟨r,rp,?_⟩
  intro k kp f cf fp
  obtain ⟨Q,p,pres,read⟩ := physical_pair_reference F window_chain_ready U
    (fun i z => (z i).1) (ind.comp (fun _ x => x.1) (fun _ => measurable_fst)) noise (firstDyadSite k)
  have wide : 2*2 ≤ ((firstDyadSite k:ℝ)+2) := by
    rw [← actualStart_eq]
    exact (show 2*2=actualStart 1 by norm_num [actualStart]).trans_le (actualStart_strictMono.monotone kp)
  have cut : cutClock k = log ((firstDyadSite k:ℝ)+2) := by rw [cutClock,actualStart_eq]
  obtain ⟨b,bp,tests⟩ := pack (by norm_num : (0:ℝ)<2) wide Q
  obtain ⟨E,W,me,mw,wp,price,fit⟩ := tests f cf fp
  have eq (z : DyadicWorld F) (sg : Bool) (t : ℝ) :
      wallRead F (firstDyadSite k) sg z t = Q.X t (cutSign sg (p z)) := by
    cases sg
    · exact (read z t).1.symm
    exact (read z t).2.symm
  have w : U.real (p ⁻¹' W) = (Q.μ.prod Q.μ).real W :=
    congrArg ENNReal.toReal (pres.measure_preimage mw.nullMeasurableSet)
  have e : U.real (p ⁻¹' E) = (Q.μ.prod Q.μ).real E :=
    congrArg ENNReal.toReal (pres.measure_preimage me.nullMeasurableSet)
  refine ⟨p ⁻¹' E,p ⁻¹' W,pres.measurable me,pres.measurable mw,by rw [w]; exact bp.trans_le wp,
    by rw [w,e]; exact price,?_⟩
  rw [cut]
  intro y good
  obtain ⟨lower,upper⟩ := fit y good
  constructor
  · intro z hz sg t ht
    rw [eq]
    exact lower hz sg t ht
  intro z hz
  exact upper (fun sg t ht => by rw [← eq]; exact hz sg t ht)

#print axioms forward_physical_box
end KiwiLean.R033
