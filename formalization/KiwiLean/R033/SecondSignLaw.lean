import KiwiLean.R033.SecondPhysicalEvent
import KiwiLean.R033.CenteredBenchmark

/-! The second Brownian channel has the exact single-window law, for arbitrary continuous walls. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem second_sign_law (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (h : ℕ) (f : ℝ → ℝ) (_cf : Continuous f) :
    let Q := clipBrownWindow F (by norm_num : (0:ℝ)<2)
      (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) h))
    W.real (physicalSecondSign F h (escapeWindow h) f) =
      Q.μ.real (below Q.X (escapeWindow h) f) := by
  intro Q
  let e := fun (i : ℕ) (z : DyadicWorld F) => (z i).1
  have I : iIndepFun e W := ind.comp (fun i (x : SignBlock F (2^i)) => x.1) (fun _ => measurable_fst)
  obtain ⟨P,p,hp,get⟩ := physical_pair_reference F window_chain_ready W e I noise h
  have ps : MeasurePreserving (Prod.snd ∘ p) W P.μ := measurePreserving_snd.comp hp
  let A := {w : C(ℝ,ℝ) | ∀ t ∈ escapeWindow h, w t ≤ f t}
  have ma : MeasurableSet A := by
    apply IsClosed.measurableSet
    simp only [A,ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  have pres : MeasurePreserving (P.path ∘ Prod.snd ∘ p) W (Q.μ.map Q.path) :=
    ⟨P.path_meas.comp ps.measurable,by
      rw [←Measure.map_map P.path_meas ps.measurable,ps.map_eq,P.path_law_unique Q]⟩
  have eq : physicalSecondSign F h (escapeWindow h) f = (P.path ∘ Prod.snd ∘ p) ⁻¹' A := by
    ext z
    change (∀ t ∈ escapeWindow h, _ ≤ f t) ↔ ∀ t ∈ escapeWindow h, P.X t (p z).2 ≤ f t
    simp only [fun t => (get z t).2,e,←Fin.sum_univ_eq_sum_range]
  rw [eq,measureReal_def,pres.measure_preimage ma.nullMeasurableSet,
    Measure.map_apply Q.path_meas ma]
  rfl

#print axioms second_sign_law
end KiwiLean.R033
