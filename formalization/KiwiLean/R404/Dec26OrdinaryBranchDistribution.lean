import KiwiLean.R404.Dec26OrdinaryFreshBranchProduct
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-! Regularity is not needed to condition on a specific microscopic
exterior.  On every positive stopping cell the full joint distribution
of the unread pockets, after arbitrary local maps, is the product of their
*unconditional* marginal distributions. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.FreshForest
open Set MeasureTheory ProbabilityTheory Filter Function
open KiwiLean.R398.Arm (finite_local_measurable)
open scoped ENNReal Classical BigOperators

theorem conditional_branch_distribution {I:Type*} [Fintype I] {Y:I→Type*} [∀i,MeasurableSpace (Y i)]
    (p:Icc (0:ℝ) 1) (V W F:Set Site) (fin:V.Finite)(screen:(Set Site → Set Site) → Prop)
    (positive:0<(siteLaw p).real (outsideCell V W F screen))(x:I→Site)
    (separate:∀ i j,i≠j→¬Walk (unseen V F) (x i) (x j))
    (X:(i:I)→Config→Y i)(localX:∀i a b,Set.EqOn a b (pocket V F (x i)) → X i a=X i b):
    (cond (siteLaw p) (outsideCell V W F screen)).map (fun w i=>X i w) =
        Measure.pi (fun i=>(siteLaw p).map (X i)) := by
  let G:=outsideCell V W F screen
  have fg : (V \ unseen V F).Finite:=fin.subset sdiff_subset
  have mg : MeasurableSet G := (cell_reads V W F screen).measurableSet fg
  have nz : (siteLaw p) G ≠0 := by
    intro hz
    change 0<((siteLaw p) G).toReal at positive
    simp [hz] at positive
  let : IsProbabilityMeasure (cond (siteLaw p) G) := cond_isProbabilityMeasure nz
  have mx(i:I):Measurable (X i):=finite_local_measurable
    (fin.subset (fun _ m=>(pocket_subset V F (x i) m).1))
    (fun a b same=>localX i a b (fun _ m=>same _ m))
  have allX:Measurable (fun w i=>X i w):=Measurable.of_eval mx
  symm
  apply Measure.pi_eq
  intro s ms
  let E(i:I):=X i ⁻¹' s i
  have read(i:I):ReadsColors (pocket V F (x i)) (E i) := by
    intro a b same
    change (X i a∈s i) ↔ (X i b∈s i)
    rw [localX i a b same]
  have pre:(fun w i=>X i w) ⁻¹' Set.pi univ s = ⋂i,E i := by
    ext w;simp [E,Set.mem_pi]
  have hp := conditional_branch_product p V W F fin screen positive x separate E read
  change ((cond (siteLaw p) G).map (fun w i=>X i w)) (Set.pi univ s)=_
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.prod_ne_top (fun i _=>measure_ne_top ((siteLaw p).map (X i)) (s i)))).mp
  rw [Measure.map_apply allX (MeasurableSet.univ_pi ms),cond_apply mg,pre,←ENNReal.div_eq_inv_mul,
    ENNReal.toReal_div,ENNReal.toReal_prod]
  simp_rw [Measure.map_apply (mx _) (ms _)]
  exact hp

#print axioms conditional_branch_distribution
end KiwiLean.R404.Triangular.GPSPlane.FreshForest
end



