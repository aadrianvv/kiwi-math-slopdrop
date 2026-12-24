import KiwiLean.R404.Dec24ShapeLiteralPairSites
import KiwiLean.R404.Dec24ShapeMarkedEnergyBudget
import KiwiLean.R404.Dec24ShapeWeakLawSupport

/-! Literal same-cluster pair observable, with both samples and all
repeated vertices included. Its restricted polynomial is supported on
the actual finite axial box, not a second independently sampled cluster. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction BigOperators Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

def shapePairAtom (h:(ShapeXY×ShapeXY)→ᵇℝ) (p:Set.Icc (0:ℝ) 1) (R:ℝ) (n:ℕ) : ℝ :=
  ∫ω in {ω:Config|clusterVolume ω=(n:ℕ∞)},KiwiLean.R404.Shape.pairEval h (exactShapeEmpirical R ω) ∂siteLaw p

theorem exactShapeWeakLaw_pair_ratio (h:(ShapeXY×ShapeXY)→ᵇℝ) (p:Set.Icc (0:ℝ) 1)
    (n:ℕ)(R:ℝ)(pos:0<fullVolumeMass p n):
    (∫μ,KiwiLean.R404.Shape.pairEval h μ ∂(exactShapeWeakLaw p n R pos:Measure (FiniteMeasure ShapeXY)))=
      shapePairAtom h p R n/fullVolumeMass p n:=by
  change (∫μ,KiwiLean.R404.Shape.pairEval h μ ∂Measure.map (exactShapeEmpirical R) (exactShapeSource p n pos:Measure Config))=_
  rw [integral_map (measurable_exactShapeWeakEmpirical R).aemeasurable
    (KiwiLean.R404.Shape.continuous_pairEval h).measurable.aestronglyMeasurable]
  change (∫ω,KiwiLean.R404.Shape.pairEval h (exactShapeEmpirical R ω) ∂(siteLaw p)[|{ω|clusterVolume ω=(n:ℕ∞)}])=_
  rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,div_eq_mul_inv]
  change (fullVolumeMass p n)⁻¹*shapePairAtom h p R n=_
  ring

def shapePairWeight (h:(ShapeXY×ShapeXY)→ᵇℝ) (R:ℝ) (x:Fin 2→Site) : ℝ :=
  (R^(-volumeExponent))^2*h (RecordCross.areaPoint R (x 0),RecordCross.areaPoint R (x 1))

theorem shapePoly_pair_exact {ω:Config} (fin:(originCluster ω).Finite) {R T:ℝ} (rp:0<R)
    (h:(ShapeXY×ShapeXY)→ᵇℝ)
    (supp:∀x:Fin 2→Site, x∉shapeTupleBox 2 R T → h (RecordCross.areaPoint R (x 0),RecordCross.areaPoint R (x 1))=0):
    shapePoly (shapeTupleBox 2 R T) (shapePairWeight h R) ω =
      KiwiLean.R404.Shape.pairEval h (exactShapeEmpirical R ω):=by
  let L:=shapeTupleBox 2 R T
  let J:=Fintype.piFinset (fun _:Fin 2=>fin.toFinset)
  let w:=shapePairWeight h R
  have mem (x:Fin 2→Site) : x∈J ↔ ω∈jointOrigin x:=by
    simp only [J,Fintype.mem_piFinset,Set.Finite.mem_toFinset,jointOrigin,Set.mem_ofPred_eq]
  have sub : L.filter (fun x=>x∈J) ⊆ J:=fun _ h'=> (mem_filter.mp h').2
  have eq : shapePoly L w ω=∑x∈J,w x:=by
    calc
      _ = ∑x∈L.filter (fun x=>x∈J),w x := by
        rw [sum_filter]
        apply sum_congr rfl
        intro x _
        by_cases hx:x∈J
        · rw [indicator_of_mem ((mem x).mp hx),ite_eq_left hx]
        · rw [indicator_of_notMem (fun t=>hx ((mem x).mpr t)),ite_eq_right hx]
      _ = _ := sum_subset sub (fun x hx hn=>by
        have hL:x∉L:=fun u=>hn (mem_filter.mpr ⟨u,hx⟩)
        simp only [w,shapePairWeight,supp x hL,mul_zero])
  rw [exactShapeEmpirical,finiteShapeSites,dite_eq_left fin,area_finite_pair_eval,Real.coe_toNNReal _ (Real.rpow_nonneg rp.le _)]
  rw [eq,←shape_two_tuple_sum fin.toFinset,Finset.mul_sum]
  rfl

#print axioms exactShapeWeakLaw_pair_ratio
#print axioms shapePoly_pair_exact
end KiwiLean.R404.Triangular
end
