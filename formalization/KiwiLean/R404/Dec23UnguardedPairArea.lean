import KiwiLean.R404.Dec23SignedFullPairBudget
import KiwiLean.R404.Dec23ShortRootCutoff
/-! Unrestricted cropped-volume probe: discarding small physical pieces
costs only true near connected pairs; the observed root is NO LONGER
conditioned to reach a macroscopic witness. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical
variable {ι:Type*} [Fintype ι]
theorem literal_pair_budget_without_guard (W I:Finset Site)(inc:I⊆W)(idx:Site→ι)(Q:ι→Set Site)(G:Site→Prop)(far:ι→Finset ι)(B:Set Site)
    {frame:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}{s t M d₀ N:ℕ}{o:Site}{r k L:ℝ}
    (sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (buf:∀y∈W,cellBuffer frame y r)(self:∀y∈W,y∈Q (idx y))
    (small:∀y∈W,Q (idx y)⊆boxAround y (s-1))
    (gate:∀y∈W,(v∈siteArmFlag critical r y→G y) ∧ (G y→v∈siteArmFlag critical (r/2) y))
    (k0:0≤k)(L0:0≤L)(φ:ℝ→ℝ)(unit:∀a,0≤φ a ∧ φ a≤1)(lip:∀a b,|φ a-φ b|≤L*|a-b|)
    (farB:∀z∈I,∀a∈Q (idx z),∀b∈B,2*r≤dist (equilateral a) (equilateral b))
    (root:∀z∈I,latticeDist o z≤d₀)(fits:d₀≤N)(rim:occupiedRim (boxAround o N)⊆B)(zero:φ 0=0)
    (sep:∀z∈I,∀j∈far (idx z),∀a∈Q (idx z),∀b∈Q j,2*r≤dist (equilateral a) (equilateral b))
    (collar:∀z∈I,∀y∈W,idx y∉far (idx z)→latticeDist z y≤M):
    let U:=thresholdBoard frame p v
    let pass:=fun z=>rootGuard U z B ∅
    let X:=k*∑z∈I,φ (k*((W.filter (fun y=>y∈sitePiece U z)).card:ℝ))
    let d:=physicalPairDiagram U W I idx Q G k B ∅
    let T:=k*((I.filter pass).card:ℝ)
    |X-pairAreaProbe far φ d|≤ k*occupationError I p r s t v+
      T*min 1 (L*(k*occupationError W p r s t v))+
      L*k^2*(nearRootPairs I W M (shortcutThresholdConfig p v)+nearRootPairs I W (d₀+N) (shortcutThresholdConfig p v)):=by
  intro U pass X d T
  let f:=fun z=>φ (k*((W.filter (fun y=>y∈sitePiece U z)).card:ℝ))
  have smallPiece (z:Site)(zi:z∈I)(miss:¬pass z):∀y∈sitePiece U z,latticeDist z y≤d₀+N:=by
    apply missed_rim_has_short_piece (root z zi) fits rim
    intro seen
    apply miss
    refine ⟨seen,?_⟩
    rintro ⟨x,_,bad⟩
    exact bad
  have missing:=cost_of_missing_root_guard I W (shortcutThresholdConfig p v) U inter_subset_left pass (d₀+N)
    smallPiece k0 L0 φ zero lip
  have cmp:=signed_full_pair_budget (p:=p) W I inc idx Q G far B ∅ sp st room buf self small gate k0 L0 φ unit lip
    farB (by intro z zi a aa b bb;exact False.elim bb) sep collar
  let Y:=k*∑z∈I,if pass z then f z else 0
  change |X-Y|≤_ at missing
  change |Y-pairAreaProbe far φ d|≤_ at cmp
  exact (abs_sub_le X Y _).trans (by linarith only [missing,cmp])

#print axioms literal_pair_budget_without_guard
end KiwiLean.R404.Triangular.RecordCross
end
