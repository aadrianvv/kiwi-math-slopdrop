import KiwiLean.R404.Dec23FullSparsePairMajorant
import KiwiLean.R404.Dec23SparsePairMeasurable
import KiwiLean.R404.Dec23PhysicalSparseMeans
import KiwiLean.R404.Dec23FivePriceExpectation
/-! The true *one-root* mean against each compact-support probe at arbitrary
bias, compared to one bounded ordinary signed pair vector, with no unknown
amplitudes or limits in the error. All five costs are original Bernoulli
probabilities/expectations at the specified finite scales. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal HeavyRim
open scoped ENNReal symmDiff Classical
variable {ι:Type*} [Fintype ι]

theorem signed_sparse_one_root_mean (W I:Finset Site)(inc:I⊆W)(idx:Site→ι)(Q:ι→Set Site)(G:ArmLabels→Site→Prop)
    (gm:∀z,MeasurableSet {v|G v z})(far:ι→Finset ι)(J active:Finset ι)(cover:∀z∈I,idx z∈active)
    (D:Finset (ι×ι))(seen:∀i∈active,∀j∈far i∪J,(i,j)∈D)
    {p:Icc (0:ℝ) 1}{s t M d₀ N m P:ℕ}{o:Site}{r k L h C:ℝ}
    (sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (self:∀y∈W,y∈Q (idx y))(small:∀y∈W,Q (idx y)⊆boxAround y (s-1))
    (gate:∀v:ArmLabels,∀y∈W,(v∈siteArmFlag critical r y→G v y) ∧ (G v y→v∈siteArmFlag critical (r/2) y))
    (k0:0≤k)(L0:0≤L)(hp:0<h)(cp:0<C)(φ:ℝ→ℝ)(unit:∀a,0≤φ a ∧ φ a≤1)(lip:∀a b,|φ a-φ b|≤L*|a-b|)
    (large:∀z∈I,boxAround z P⊆(W:Set Site))(cut:∀n:ℕ,m≤n→φ (k*(n:ℝ))=0)
    (farB:∀z∈I,∀a∈Q (idx z),∀b∈finiteTerminalUnion J Q,2*r≤dist (equilateral a) (equilateral b))
    (root:∀z∈I,latticeDist o z≤d₀)(fits:d₀≤N)(rim:occupiedRim (boxAround o N)⊆finiteTerminalUnion J Q)(zero:φ 0=0)
    (sep:∀z∈I,∀j∈far (idx z),∀a∈Q (idx z),∀b∈Q j,2*r≤dist (equilateral a) (equilateral b))
    (collar:∀z∈I,∀y∈W,idx y∉far (idx z)→latticeDist z y≤M):
    let B:=finiteTerminalUnion J Q
    let A:={u|fullStatistic (cropCode m) u≠boxStatistic (cropCode m) P u}
    let data:=fun v=>trueEdgeData (openSites (shortcutThresholdConfig p v)) W I idx Q (G v) k D
    let Y:=fun v=>min C (max 0 (pairAreaProbe far φ (deckPairDiagram D J (data v))))
    |k*(I.card:ℝ)*(∫w,fullStatistic (fun n=>φ (k*(n:ℝ))) w ∂siteLaw p)-(∫v,Y v ∂shortcutUniformProduct)|≤
      k*((I.card:ℝ)*(siteLaw p).real A)+k*(∫v,occupationError I p r s t v ∂shortcutUniformProduct)+
      (h+1/C)*(∫w,(k*spanRootCount I B w)^2 ∂siteLaw p)+((L*k)/(4*h))*(∫v,occupationError W p r s t v ∂shortcutUniformProduct)+
      L*k^2*(∫w,nearRootPairs I W M w+nearRootPairs I W (d₀+N) w ∂siteLaw p):=by
  intro B A data Y
  let w:=shortcutThresholdConfig p
  let f:=fun n:ℕ=>φ (k*(n:ℝ))
  let X:=fun v=>k*∑z∈I,fullStatistic f (shiftConfig z (w v))
  let bad:=fun v=>spatialBandCount I A (w v)
  let T:=fun x:Config=>(k*spanRootCount I B x)^2
  let S:=fun x:Config=>nearRootPairs I W M x+nearRootPairs I W (d₀+N) x
  have hc:Continuous φ:=by
    apply (LipschitzWith.of_dist_le_mul (K:=⟨L,L0⟩) ?_).continuous
    intro x y
    change |φ x-φ y|≤L*|x-y|
    exact lip x y
  have iX:=physical_root_sum p I k f (fun n=>unit _)
  have iY:=integrable_capped_signed_edge_read p W I idx Q G gm k D J far hc cp.le
  have iB:=crop_count_on_labels p I m P
  have iT:Integrable T (siteLaw p):=integrable_spanRootSq p I B k
  have iS:Integrable S (siteLaw p):=(integrable_nearRootPairs p I W M).add (integrable_nearRootPairs p I W (d₀+N))
  have raw:=expectation_five_prices shortcutUniformProduct X Y bad (occupationError I p r s t) (T ∘ w)
    (occupationError W p r s t) (S ∘ w) k k (h+1/C) ((L*k)/(4*h)) (L*k^2) iX.1 iY iB.1
    (integrable_occupationError I p r s t) ((measurePreserving_shortcutThresholdConfig p).integrable_comp_of_integrable iT)
    (integrable_occupationError W p r s t) ((measurePreserving_shortcutThresholdConfig p).integrable_comp_of_integrable iS)
    (fun v=>full_volume_vs_sparse_pair_budget W I inc idx Q (G v) far J active cover D seen sp st room self small (gate v)
      k0 L0 hp cp φ unit lip large cut farB root fits rim zero sep collar)
  change |(∫v,X v ∂shortcutUniformProduct)-(∫v,Y v ∂shortcutUniformProduct)|≤_ at raw
  rw [show (∫v,X v ∂shortcutUniformProduct)=_ from iX.2,show (∫v,bad v ∂shortcutUniformProduct)=_ from iB.2,
    show (∫v,(T ∘ w) v ∂shortcutUniformProduct)=(∫x,T x ∂siteLaw p) from physical_label_integral p _ iT.aestronglyMeasurable,
    show (∫v,(S ∘ w) v ∂shortcutUniformProduct)=(∫x,S x ∂siteLaw p) from physical_label_integral p _ iS.aestronglyMeasurable] at raw
  exact raw

#print axioms signed_sparse_one_root_mean
end KiwiLean.R404.Triangular.RecordCross
end
