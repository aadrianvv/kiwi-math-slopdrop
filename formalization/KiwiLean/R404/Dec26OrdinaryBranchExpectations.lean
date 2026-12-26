import KiwiLean.R404.Dec26OrdinaryBranchDistribution
import KiwiLean.R404.TriangularArmTranslation
import Mathlib.MeasureTheory.Integral.Pi

/-! Exact observer identity. Translate the lattice coordinate in each
different uncovered pocket to its OWN origin. A local reading may inspect
its entire microscopic colouring. Its conditional product moment, in the
original field, factors into unconditional moments of the translated
readings. There is no inequality with an inverse small exterior price. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.FreshForest
open Set MeasureTheory ProbabilityTheory Filter Function
open KiwiLean.R398.Arm (finite_local_measurable)
open scoped ENNReal Classical BigOperators

theorem conditional_observer_product {I:Type*} [Fintype I] (p:Icc (0:ℝ) 1)
    (V W F:Set Site)(fin:V.Finite)(screen:(Set Site → Set Site) → Prop)
    (positive:0<(siteLaw p).real (outsideCell V W F screen))(x:I→Site)
    (separate:∀ i j,i≠j→¬Walk (unseen V F) (x i) (x j))
    (X:I→Config→ℝ)(loc:∀i a b,Set.EqOn a b ((fun z=>(x i)+z) ⁻¹' pocket V F (x i)) → X i a=X i b):
    (∫ w, ∏ i,X i (shiftConfig (x i) w) ∂(cond (siteLaw p) (outsideCell V W F screen))) =
        ∏ i, ∫ w,X i w ∂(siteLaw p) := by
  let Y:=fun i w=>X i (shiftConfig (x i) w)
  have localY(i:I)(a b:Config)(same:Set.EqOn a b (pocket V F (x i))) : Y i a=Y i b :=
    loc i _ _ (fun _ m=>same m)
  have mx(i:I):Measurable (X i):=finite_local_measurable
    (U:=(fun z=>(x i)+z) ⁻¹' pocket V F (x i))
    ((fin.subset (fun _ m=>(pocket_subset V F (x i) m).1)).preimage ((Equiv.addLeft (x i)).injective.injOn))
    (fun a b same=>loc i a b (fun _ m=>same _ m))
  have my(i:I):Measurable (Y i):=(mx i).comp (measurePreserving_shiftConfig p (x i)).measurable
  have mall:Measurable (fun w i=>Y i w):=Measurable.of_eval my
  let G:=outsideCell V W F screen
  have fact:=conditional_branch_distribution p V W F fin screen positive x separate Y localY
  have tr(i:I):(siteLaw p).map (Y i)=(siteLaw p).map (X i) := by
    change (siteLaw p).map (X i ∘ shiftConfig (x i))=_
    rw [←Measure.map_map (mx i) (measurePreserving_shiftConfig p _).measurable,
      (measurePreserving_shiftConfig p _).map_eq]
  have mm:Measurable (fun z:I→ℝ=>∏ i,z i):=Finset.measurable_prod _ (fun i _=>measurable_pi_apply i)
  calc
    _ = ∫ z:I→ℝ, ∏ i,z i ∂((cond (siteLaw p) G).map (fun w i=>Y i w)) :=
      (integral_map mall.aemeasurable mm.aestronglyMeasurable).symm
    _ = ∫ z:I→ℝ, ∏ i,z i ∂(Measure.pi (fun i=>(siteLaw p).map (X i))) := by
      rw [fact]; simp_rw [tr]
    _ = ∏ i, ∫ t:ℝ,t ∂((siteLaw p).map (X i)) :=
      integral_fintype_prod_eq_prod (fun (_:I) (t:ℝ)=>t)
    _ = _ := Finset.prod_congr rfl fun i _=>integral_map (mx i).aemeasurable measurable_id.aestronglyMeasurable

#print axioms conditional_observer_product
end KiwiLean.R404.Triangular.GPSPlane.FreshForest
end

