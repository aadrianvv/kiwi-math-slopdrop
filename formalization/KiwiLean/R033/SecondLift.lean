import KiwiLean.R033.SecondBrown
import KiwiLean.R033.DyadicPairIndep

/-! Read the second channel from each of two independent copies. All local information about the original second copy is retained. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

def secondLift (F : FBM.{0} (1/2)) (p : DyadicWorld F × DyadicWorld F) :
    DyadicWorld (secondBrown F) := fun i => (((p.1 i).1,(p.2 i).1),(p.2 i).2)

def secondRecover (F : FBM.{0} (1/2)) (z : DyadicWorld (secondBrown F)) :
    DyadicWorld F := fun i => ((z i).1.2,(z i).2)

theorem secondRecover_meas (F : FBM.{0} (1/2)) : Measurable (secondRecover F) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).fst.snd).prodMk (measurable_pi_apply i).snd

theorem secondLift_meas (F : FBM.{0} (1/2)) : Measurable (secondLift F) := by
  apply Measurable.of_eval
  intro i
  have a : Measurable (fun z : DyadicWorld F => z i) := measurable_pi_apply _
  exact ((a.fst.comp measurable_fst).prodMk (a.fst.comp measurable_snd)).prodMk
    (a.snd.comp measurable_snd)

def secondLaw (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F)) :=
  (W.prod W).map (secondLift F)

theorem secondLaw_preserving (W : Measure (DyadicWorld F)) :
    MeasurePreserving (secondLift F) (W.prod W) (secondLaw F W) :=
  ⟨secondLift_meas F,rfl⟩

theorem secondLaw_prob (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W] :
    IsProbabilityMeasure (secondLaw F W) :=
  ⟨by unfold secondLaw; rw [Measure.map_apply (secondLift_meas _) MeasurableSet.univ]; simp⟩

theorem secondLaw_noise (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (i : ℕ) :
    MeasurePreserving (fun z : DyadicWorld (secondBrown F) => (z i).1) (secondLaw F W)
      ((secondBrown F).μ.prod (secondBrown F).μ) := by
  refine ⟨(measurable_pi_apply i).fst,?_⟩
  rw [secondLaw,Measure.map_map (measurable_pi_apply i).fst (secondLift_meas _)]
  exact ((noise i).prod (noise i)).map_eq

theorem secondLaw_indep (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W) :
    iIndepFun (fun (i : ℕ) (z : DyadicWorld (secondBrown F)) => z i) (secondLaw F W) := by
  let V := secondLaw F W
  let : IsProbabilityMeasure V := secondLaw_prob W
  let read := fun (i : ℕ) (z : DyadicWorld F × DyadicWorld F) => secondLift F z i
  have m (i) : Measurable (read i) := (measurable_pi_apply i).comp (secondLift_meas _)
  have iid : iIndepFun read (W.prod W) := (dyadic_pair_indep W ind).comp
    (fun _ z => ((z.1.1,z.2.1),z.2.2))
    (fun _ => (measurable_fst.fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ => measurable_pi_apply _)).mpr
  have eq (i : ℕ) : V.map (fun z => z i) = (W.prod W).map (read i) :=
    Measure.map_map (measurable_pi_apply i) (secondLift_meas _)
  change V.map id = Measure.infinitePi (fun i => V.map (fun z => z i))
  simp_rw [Measure.map_id,eq]
  exact iid.map_fun_eq_infinitePi_map m

#print axioms secondLaw_indep
end KiwiLean.R033
