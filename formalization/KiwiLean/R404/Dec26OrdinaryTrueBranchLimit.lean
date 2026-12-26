import KiwiLean.R404.Dec26OrdinaryBranchWeakProducts
import KiwiLean.R404.Dec26OrdinaryTrueClusterLimit
import Mathlib.Logic.Equiv.Fin.Basic

/-! No limiting law is supplied. For each mesh, condition on an arbitrary
positive event recording the wired exterior and all its boundary subwires.
All the actual coloured catalogues in finitely many separated fresh chambers
have a common weak subsequential limit equal to the independent product of
their marginal laws. There is no lower bound on the cell probabilities.
This is a spatial exploration property, not identification with CLE. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set MeasureTheory ProbabilityTheory Filter Function FreshForest TopologicalSpace
open RimRead.CCKRoom KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped ENNReal Classical Topology
attribute [local instance] coordMeas coordBorel

theorem branches_have_product_limit (a:ℕ)(A:ℕ→ForestAt (Fin (a+1)))
    (fair:∀n,(A n).p=critical)(L:ℕ)(board:∀n,(A n).V⊆boxAround 0 (L*(n+1)))
    (d:Fin (a+1)→ℕ→ℝ)(pos:∀ i j,0<d i j)(c:Fin (a+1)→ℕ→Bool) :
    ∃ (Q:Fin (a+1)→ProbabilityMeasure childData) (k:ℕ→ℕ),StrictMono k ∧
      Tendsto (fun m=>(A (k m)).forestLaw (k m) d c) atTop (𝓝 (ProbabilityMeasure.pi Q)) ∧
      (∀i,Tendsto (fun m=>(A (k m)).oneLaw (k m) d c i) atTop (𝓝 (Q i))) ∧
      ∀ i, ∀ᵐ z ∂(Q i:Measure childData), (∀t,∀ᶠ j in atTop,z t j=cckPad) ∧
        ∀t j,z t j=cckPad ∨ IsPreconnected (z t j:Set (ℝ×ℝ)) ∧ d i t≤Metric.diam (z t j:Set (ℝ×ℝ)) := by
  let e:=Nat.divModEquiv (a+1)
  let V:=fun b n:ℕ=>pocket (A n).V (A n).F ((A n).x (e b).2)
  have f(b n):(V b n).Finite:=pocketFinite (A n).fin _ _
  have within(b n):V b n⊆boxAround 0 (L*(n+1)) :=
    fun _ m=>board n (pocket_subset _ _ _ m).1
  let d':=fun b:ℕ=>d (e b).2 (e b).1
  let c':=fun b:ℕ=>c (e b).2 (e b).1
  obtain ⟨_,P,k,hk,weak,_,tail⟩:=true_common_panels (fun _=>L) V f within d'
    (fun b=>pos _ _) c'
  have cont:=true_cluster_support V f d' c' k P weak
  let row:Fin (a+1)→(ℕ→ℕ→PointCloud)→childData:=fun i z t=>z (e.symm (t,i))
  have hr(i):Continuous (row i):=continuous_pi (fun t=>continuous_apply _)
  let Q:=fun i=>ProbabilityMeasure.map P (row i)
  have idn(n:ℕ)(i:Fin (a+1)) :
      ProbabilityMeasure.map (fullPanelLaw V f d' c' n) (row i)=(A n).oneLaw n d c i := by
    apply Subtype.ext
    change ((siteLaw critical).map (sameFieldPanel V f d' c' n)).map (row i) =
      (siteLaw (A n).p).map (childList n (A n).V (A n).F (A n).fin ((A n).x i) (d i) (c i))
    rw [Measure.map_map (hr i).measurable (sameFieldPanel_measurable V f d' c' n),fair n]
    congr 1
    funext w t j
    simp only [Function.comp_apply,row,sameFieldPanel,childList,clusterCatalogue,V,d',c',
      Equiv.apply_symm_apply]
  have hw(i):Tendsto (fun m=>(A (k m)).oneLaw (k m) d c i) atTop (𝓝 (Q i)) := by
    simpa only [Function.comp_apply,idn] using
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ weak (hr i))
  refine ⟨Q,k,hk,limit_of_conditional_branches A d c k Q hw,hw,?_⟩
  intro i
  have ev(t j:ℕ):Measurable (fun z:childData=>z t j):=(measurable_pi_apply j).comp (measurable_pi_apply t)
  have tailM(t:ℕ):Measurable (fun z:childData=>∀ᶠ j in atTop,z t j=cckPad) := by
    simp only [eventually_atTop]
    exact Measurable.exists (fun K:ℕ=>Measurable.forall (fun j:ℕ=>
      measurable_const.imp ((ev t j).eq_const cckPad)))
  have good(t j:ℕ):Measurable (fun z:childData=>z t j∈KiwiLean.R404.OrdinaryListLimit.genuineSlot cckPad (d i t)) :=
    measurableSet_setOfPred.mp ((KiwiLean.R404.OrdinaryListLimit.closed_genuine_slot _ _).measurableSet.preimage (ev t j))
  apply (ae_map_iff (hr i).aemeasurable ((Measurable.forall tailM).and
    (Measurable.forall (fun t=>Measurable.forall (good t)))).setOf).mpr
  filter_upwards [tail,cont] with z ht hc
  constructor
  · exact fun t=>ht (e.symm (t,i))
  · intro t j
    change z (e.symm (t,i)) j=cckPad ∨ IsPreconnected (z (e.symm (t,i)) j : Set (ℝ×ℝ)) ∧ d i t≤Metric.diam (z (e.symm (t,i)) j : Set (ℝ×ℝ))
    simpa only [d',Equiv.apply_symm_apply] using hc (e.symm (t,i)) j

#print axioms branches_have_product_limit
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end


