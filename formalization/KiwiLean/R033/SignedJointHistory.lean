import KiwiLean.R033.PhysicalReverseHistory
import KiwiLean.R033.PhysicalSmoothCoordinates

/-! The two entire histories are independent before conditioning.
The unused raw marks in each row need not be independent of the noise. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal MeasureTheory Topology

theorem batch_history_factor (F : FBM.{0} (1/2)) (h K : ℕ) (s : ℝ) (base : DyadicWorld F) :
    ∃ R : (Fin (prefixCover h) → F.Ω) → ReverseHistory, Measurable R ∧
      ∀ sg z, reversePhysicalHistory F h K sg s z =
        R (fun i => cutSign sg (z i.val).1) := by
  let fill : (Fin (prefixCover h) → F.Ω) → DyadicWorld F := fun w i =>
    if hi : i < prefixCover h then ((w ⟨i,hi⟩,w ⟨i,hi⟩),(base i).2) else base i
  have mf : Measurable fill := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i < prefixCover h
    · simp only [fill,dite_eq_left hi]
      exact ((measurable_pi_apply _).prodMk (measurable_pi_apply _)).prodMk measurable_const
    · simp only [fill,dite_eq_right hi]
      exact measurable_const
  refine ⟨reversePhysicalHistory F h K false s ∘ fill,
    (reversePhysicalHistory_meas ..).comp mf,?_⟩
  intro sg z
  funext j
  ext t
  simp only [Function.comp_apply,reversePhysicalHistory,reversePhysicalPath,
    ContinuousMap.coe_mk,physicalHalfRead,splitRead]
  apply sum_congr rfl
  intro i hi
  simp only [fill,dite_eq_left (mem_range.mp hi),cutSign,Bool.false_eq_true,ite_false]

theorem signed_joint_history (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (h K : ℕ) (s : ℝ) :
    ∃ U : Measure ReverseHistory, IsProbabilityMeasure U ∧ ∀ sg : Bool,
      MeasurePreserving (fun z => (reversePhysicalHistory F h K sg s z,
        reversePhysicalHistory F h K (!sg) s z)) W (U.prod U) := by
  obtain ⟨z,_⟩ := (ae_of_all W (fun _ => trivial)).exists
  obtain ⟨R,mr,hR⟩ := batch_history_factor F h K s z
  let e (i : ℕ) (v : DyadicWorld F) := (v i).1
  let η := Measure.pi (fun _ : Fin (prefixCover h) => F.μ)
  let U := η.map R
  have p : MeasurePreserving R η U := ⟨mr,rfl⟩
  have law := pairedBatch_law W F.μ e (ind.comp (fun _ x => x.1) (fun _ => measurable_fst))
    noise (prefixCover h)
  let _ : IsProbabilityMeasure U := (Measure.isProbabilityMeasure_map_iff mr.aemeasurable).mpr inferInstance
  have both : MeasurePreserving (fun z => (reversePhysicalHistory F h K false s z,
      reversePhysicalHistory F h K true s z)) W (U.prod U) := by
    simp_rw [hR]
    exact (p.prod p).comp law
  refine ⟨U,inferInstance,?_⟩
  rintro (_|_)
  · exact both
  · exact Measure.measurePreserving_swap.comp both

#print axioms signed_joint_history
end KiwiLean.R033
