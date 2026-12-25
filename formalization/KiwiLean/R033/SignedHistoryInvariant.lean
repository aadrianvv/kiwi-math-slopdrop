import KiwiLean.R033.SignedHistoryEvent
import KiwiLean.R033.IndependentConditionedPrefix

/-! Stationarity of the literal dyadic prefix update after joint
conditioning on the two signs. The second sign is integrated out before
passing to any weak limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal MeasureTheory Topology

theorem signed_history_invariant (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h K : ℕ} (dy : (h:ℝ)+2 = actualStart K) (sg : Bool) (s l : ℝ) (f : ℝ → ℝ)
    {m : ℕ} {γ : Measure (ReverseHead m)} [IsProbabilityMeasure γ]
    {σ : Measure ReverseHistory} [IsProbabilityMeasure σ]
    (prod : MeasurePreserving (reverseSplit m ∘ reversePhysicalHistory F h K sg s) W (γ.prod σ))
    {P : ProbabilityMeasure ReverseHistory}
    (law : let b := cutClock K-s
           MeasurePreserving (reversePhysicalHistory F h K sg s)
             (ProbabilityTheory.cond W (physicalSignedEvent F h (Icc (l+b) (cutClock K))
               (fun t => f (t-b)) (fun t => f (t-b)))) (P : Measure ReverseHistory)) :
    prefixUpdateKernel γ (reverseAccept m (Icc l s) f) ∘ₘ (P : Measure _).map (reverseSplit m) =
      (P : Measure _).map (reverseSplit m) := by
  obtain ⟨U,_,joint⟩ := signed_joint_history F W ind noise h K s
  let R := reversePhysicalHistory F h K sg s
  let V := reversePhysicalHistory F h K (!sg) s
  have first : MeasurePreserving R W U := measurePreserving_fst.comp (joint sg)
  have sm := (reverseSplit_continuous m).measurable
  have move : MeasurePreserving (reverseSplit m) U (γ.prod σ) := by
    refine ⟨sm,?_⟩
    rw [← first.map_eq,Measure.map_map sm first.measurable]
    exact prod.map_eq
  have pair : MeasurePreserving (fun z => (reverseSplit m (R z),V z)) W ((γ.prod σ).prod U) :=
    (move.prod (MeasurePreserving.id U)).comp (joint sg)
  let b := cutClock K-s
  let E := physicalSignedEvent F h (Icc (l+b) (cutClock K)) (fun t => f (t-b)) (fun t => f (t-b))
  have event : E = (fun z => (reverseSplit m (R z),V z)) ⁻¹'
      (reverseAccept m (Icc l s) f ×ˢ historyTest (Icc l s) f) := by
    rw [show E = _ from signed_history_event F dy sg s l f]
    ext z
    simp only [mem_preimage,mem_prod]
    exact and_congr (Set.ext_iff.mp (historyTest_split m (Icc l s) f).symm (R z)) Iff.rfl
  change MeasurePreserving R (ProbabilityTheory.cond W E) (P : Measure _) at law
  rw [← law.map_eq, Measure.map_map sm law.measurable]
  exact independent_conditioned_prefix (p:=reverseSplit m ∘ R) (q:=V) pair
    (reverseAccept_closed ..).measurableSet (historyTest_meas ..) event

#print axioms signed_history_invariant
end KiwiLean.R033
