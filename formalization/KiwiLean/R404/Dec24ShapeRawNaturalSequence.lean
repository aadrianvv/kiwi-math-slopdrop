import KiwiLean.R404.Dec24ShapeRawExactSequences
import KiwiLean.R404.Dec24ShapeNaturalProfilePackage

/-! The natural-scale statements likewise hold for unaltered raw input
sequences: positivity of the conditioning atom is proved, not required.
Any finite undefined prefix has no effect on a weak or integral limit. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

theorem raw_natural_positive (llt:ScalarLLT) {z:ℝ}
    (n:ℕ→ℕ)(p:ℕ→Set.Icc (0:ℝ) 1)(large:Tendsto n atTop atTop)
    (bias:Tendsto (fun i=>((p i:ℝ)-1/2)*(n i:ℝ)^(36/91:ℝ)) atTop (𝓝 z)):
    ∀ᶠ i in atTop,0<n i ∧ 0<fullVolumeMass (p i) (n i):=by
  let R (i:ℕ):=shapeNaturalScale (n i)
  have rg:Tendsto R atTop atTop:=(tendsto_rpow_atTop (div_pos one_pos volumeExponent_pos)).comp
    (tendsto_natCast_atTop_atTop.comp large)
  have rb:Tendsto (fun i=>((p i:ℝ)-1/2)*(R i)^(3/4:ℝ)) atTop (𝓝 z):=by
    convert bias using 1
    funext i; congr 1
    dsimp only [R,shapeNaturalScale]
    rw [←Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num [volumeExponent]
  have rs:Tendsto (fun i=>(n i:ℝ)/(R i)^volumeExponent) atTop (𝓝 1):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [large.eventually_gt_atTop 0] with i hi
    dsimp only [R,shapeNaturalScale]
    rw [←Real.rpow_mul (Nat.cast_nonneg _),one_div,inv_mul_cancel₀ volumeExponent_pos.ne',Real.rpow_one,div_self (by exact_mod_cast hi.ne')]
  exact (raw_eventually_positive llt (by norm_num:0<(1:ℝ)) R p n rg rb rs).and
    (large.eventually_gt_atTop 0) |>.mono (fun i h=>⟨h.2,h.1.2⟩)

theorem raw_natural_transfer (llt:ScalarLLT) {z:ℝ} {Y:Type*} [TopologicalSpace Y]
    (F:ProbabilityMeasure ShapeSpace→Y) (q:Y)
    (known:∀(n:ℕ→ℕ)(p:ℕ→Set.Icc (0:ℝ) 1), (∀i,0<n i) →
      ∀pos:∀i,0<fullVolumeMass (p i) (n i), Tendsto n atTop atTop →
      Tendsto (fun i=>((p i:ℝ)-1/2)*(n i:ℝ)^(36/91:ℝ)) atTop (𝓝 z) →
      Tendsto (fun i=>F (exactShapeWeakLaw (p i) (n i) (shapeNaturalScale (n i)) (pos i))) atTop (𝓝 q))
    (n:ℕ→ℕ)(p:ℕ→Set.Icc (0:ℝ) 1)(large:Tendsto n atTop atTop)
    (bias:Tendsto (fun i=>((p i:ℝ)-1/2)*(n i:ℝ)^(36/91:ℝ)) atTop (𝓝 z)):
    Tendsto (fun i=>F (totalExactShapeLaw (p i) (n i) (shapeNaturalScale (n i)))) atTop (𝓝 q):=by
  obtain ⟨N,hN⟩:=eventually_atTop.1 (raw_natural_positive llt n p large bias)
  let g (i:ℕ):=max i N
  have gp (i:ℕ):N≤g i:=le_max_right _ _
  have gL:Tendsto g atTop atTop:=tendsto_atTop.2 fun k=>
    (eventually_ge_atTop k).mono (fun i hi=>hi.trans (le_max_left i N))
  have H:=known (n ∘ g) (p ∘ g) (fun i=>(hN _ (gp i)).1) (fun i=>(hN _ (gp i)).2) (large.comp gL) (bias.comp gL)
  apply H.congr'
  filter_upwards [eventually_ge_atTop N] with i hi
  have gi:g i=i:=max_eq_left hi
  apply congrArg F
  calc
    _ = totalExactShapeLaw (p (g i)) (n (g i)) (shapeNaturalScale (n (g i))) := by
      exact (totalExactShapeLaw_of_pos _ _ _ (hN _ (gp i)).2).symm
    _ = _ := by rw [gi]

theorem natural_profile_on_raw_inputs (llt:ScalarLLT) {Q:ℝ→ProbabilityMeasure ShapeSpace}
    (pack:NaturalProfileConclusions Q) (z:ℝ) (n:ℕ→ℕ) (p:ℕ→Set.Icc (0:ℝ) 1)
    (large:Tendsto n atTop atTop)
    (bias:Tendsto (fun i=>((p i:ℝ)-1/2)*(n i:ℝ)^(36/91:ℝ)) atTop (𝓝 z)):
    let P:=fun i=>totalExactShapeLaw (p i) (n i) (shapeNaturalScale (n i))
    Tendsto (fun i=>(P i).map shapeGyration) atTop (𝓝 ((Q z).map shapeGyration)) ∧
    (∀q:ℝ,0<q→Tendsto (fun i=>∫μ,(shapeGyration μ)^q ∂(P i:Measure ShapeSpace)) atTop
      (𝓝 (∫μ,(shapeGyration μ)^q ∂(Q z:Measure ShapeSpace)))) ∧
    Tendsto (fun i=>physicalCenteredProfile (P i)) atTop (𝓝 (physicalCenteredProfile (Q z))):=by
  refine ⟨raw_natural_transfer llt (fun P=>P.map shapeGyration) _
    (fun n p hp pos hl hb=>(pack.sequential z n p hp pos hl hb).1) n p large bias,?_,
    raw_natural_transfer llt physicalCenteredProfile _
    (fun n p hp pos hl hb=>(pack.sequential z n p hp pos hl hb).2.2) n p large bias⟩
  intro q qp
  exact raw_natural_transfer llt (fun P=>∫μ,(shapeGyration μ)^q ∂(P:Measure ShapeSpace)) _
    (fun n p hp pos hl hb=>(pack.sequential z n p hp pos hl hb).2.1 q qp) n p large bias

#print axioms raw_natural_positive
#print axioms natural_profile_on_raw_inputs
end KiwiLean.R404.Triangular.Shape
end
