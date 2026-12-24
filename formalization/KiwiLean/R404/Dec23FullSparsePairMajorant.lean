import KiwiLean.R404.Dec23PhysicalCappedPairPrice
import KiwiLean.R404.Dec23SpatialAllRootCrop
import KiwiLean.R404.Dec23SparsePairReads
/-! An actual spatial average of the unrestricted entire-plane finite cluster
(infinite clusters contribute zero), versus one bounded continuous statistic
of the signed ordinary separated disk-pair flags and old occupation weights.
Only the coarse-root second moment occurs, independently of the fine cells. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal HeavyRim
open scoped ENNReal symmDiff Classical
variable {ι:Type*} [Fintype ι]

theorem full_volume_vs_sparse_pair_budget (W I:Finset Site)(inc:I⊆W)(idx:Site→ι)(Q:ι→Set Site)(G:Site→Prop)(far:ι→Finset ι)
    (J active:Finset ι)(cover:∀z∈I,idx z∈active)(D:Finset (ι×ι))(seen:∀i∈active,∀j∈far i∪J,(i,j)∈D)
    {p:Icc (0:ℝ) 1}{v:ArmLabels}{s t M d₀ N m P:ℕ}{o:Site}{r k L h C:ℝ}
    (sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (self:∀y∈W,y∈Q (idx y))(small:∀y∈W,Q (idx y)⊆boxAround y (s-1))
    (gate:∀y∈W,(v∈siteArmFlag critical r y→G y) ∧ (G y→v∈siteArmFlag critical (r/2) y))
    (k0:0≤k)(L0:0≤L)(hp:0<h)(cp:0<C)(φ:ℝ→ℝ)(unit:∀a,0≤φ a ∧ φ a≤1)(lip:∀a b,|φ a-φ b|≤L*|a-b|)
    (large:∀z∈I,boxAround z P⊆(W:Set Site))(cut:∀n:ℕ,m≤n→φ (k*(n:ℝ))=0)
    (farB:∀z∈I,∀a∈Q (idx z),∀b∈finiteTerminalUnion J Q,2*r≤dist (equilateral a) (equilateral b))
    (root:∀z∈I,latticeDist o z≤d₀)(fits:d₀≤N)(rim:occupiedRim (boxAround o N)⊆finiteTerminalUnion J Q)(zero:φ 0=0)
    (sep:∀z∈I,∀j∈far (idx z),∀a∈Q (idx z),∀b∈Q j,2*r≤dist (equilateral a) (equilateral b))
    (collar:∀z∈I,∀y∈W,idx y∉far (idx z)→latticeDist z y≤M):
    let w:=shortcutThresholdConfig p v
    let B:=finiteTerminalUnion J Q
    let data:=trueEdgeData (openSites w) W I idx Q G k D
    let X:=k*∑z∈I,fullStatistic (fun n=>φ (k*n)) (shiftConfig z w)
    let T:=k*spanRootCount I B w
    let bad:=spatialBandCount I {u|fullStatistic (cropCode m) u≠boxStatistic (cropCode m) P u} w
    |X-min C (max 0 (pairAreaProbe far φ (deckPairDiagram D J data)))|≤
      k*bad+k*occupationError I p r s t v+
      (h+1/C)*T^2+((L*k)/(4*h))*occupationError W p r s t v+
      L*k^2*(nearRootPairs I W M w+nearRootPairs I W (d₀+N) w):=by
  intro w B data X T bad
  let f:=fun n:ℕ=>φ (k*(n:ℝ))
  have U:thresholdBoard univ p v=openSites w:=inter_univ _
  have sub (z:Site):((W.filter (fun y=>y∈sitePiece (openSites w) z)):Set Site)=spatialCluster w z∩(W:Set Site):=by
    ext y
    simp only [Finset.mem_coe,Finset.mem_filter,Set.mem_inter_iff]
    exact and_comm
  have count (z:Site):(spatialCluster w z∩(W:Set Site)).ncard=(W.filter (fun y=>y∈sitePiece (openSites w) z)).card:=by
    rw [←sub,Set.ncard_coe_finset]
  have guard (z:Site):rootGuard (openSites w) z B ∅↔hitsPiece (openSites w) z B:=by
    constructor
    · exact And.left
    · exact fun hz=>⟨hz,fun ⟨_,_,bad⟩=>bad⟩
  have cutPrice:=per_root_crop_loss w I (W:Set Site) W.finite_toSet m P large f (fun a=>unit _) cut
  have cmp:=literal_capped_pair_price (frame:=univ) (p:=p) W I inc idx Q G far B sp st room (fun _ _ _ _=>mem_univ _) self small gate
     k0 L0 hp cp φ unit lip farB root fits rim zero sep collar
  simp only [U,guard] at cmp
  have te:T=k*((I.filter (fun z=>hitsPiece (openSites w) z B)).card:ℝ):=by dsimp only [T];rw [spanRootCount_eq]
  rw [te]
  have Dtrue:=sparse_read_is_exact (openSites w) W I idx Q G k J far active cover D seen φ
  rw [show pairAreaProbe far φ (deckPairDiagram D J data)=_ from Dtrue]
  let Z:=k*(∑z∈I,f (spatialCluster w z∩(W:Set Site)).ncard)
  have closer:|X-Z|≤k*bad:=by
    change |k*_ -k*_|≤_
    rw [←mul_sub,abs_mul,abs_of_nonneg k0]
    exact mul_le_mul_of_nonneg_left cutPrice k0
  have last:|Z-min C (max 0 (pairAreaProbe far φ (physicalPairDiagram (openSites w) W I idx Q G k B ∅)))|≤ k*occupationError I p r s t v+
      (h+1/C)*(k*((I.filter (fun z=>hitsPiece (openSites w) z B)).card:ℝ))^2+((L*k)/(4*h))*occupationError W p r s t v+
      L*k^2*(nearRootPairs I W M w+nearRootPairs I W (d₀+N) w):=by
    dsimp only [Z,f]
    simp_rw [count]
    exact cmp
  exact (abs_sub_le X Z _).trans ((add_le_add closer last).trans_eq (by abel))

#print axioms full_volume_vs_sparse_pair_budget
end KiwiLean.R404.Triangular.RecordCross
end
