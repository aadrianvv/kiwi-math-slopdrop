import KiwiLean.R404.Dec23UnguardedPairArea
import KiwiLean.R404.Dec23ActualGuardMoments
import KiwiLean.R404.Dec23PairProxyCap
import KiwiLean.R404.Dec23PhysicalSignedRead
/-! Unrestricted cropped physical mass versus an honest bounded ordinary
pair-law statistic. Clamp only the proxy and charge its truncation
against the coarse guard (never the unguarded root count or the microscopic
cell mass). This permits the bounded weak-law test before removing the cap. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical
variable {ι:Type*} [Fintype ι]

theorem literal_capped_pair_price (W I:Finset Site)(inc:I⊆W)(idx:Site→ι)(Q:ι→Set Site)(G:Site→Prop)(far:ι→Finset ι)(B:Set Site)
    {frame:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}{s t M d₀ N:ℕ}{o:Site}{r k L h J:ℝ}
    (sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (buf:∀y∈W,cellBuffer frame y r)(self:∀y∈W,y∈Q (idx y))
    (small:∀y∈W,Q (idx y)⊆boxAround y (s-1))
    (gate:∀y∈W,(v∈siteArmFlag critical r y→G y) ∧ (G y→v∈siteArmFlag critical (r/2) y))
    (k0:0≤k)(L0:0≤L)(hp:0<h)(jp:0<J)(φ:ℝ→ℝ)(unit:∀a,0≤φ a ∧ φ a≤1)(lip:∀a b,|φ a-φ b|≤L*|a-b|)
    (farB:∀z∈I,∀a∈Q (idx z),∀b∈B,2*r≤dist (equilateral a) (equilateral b))
    (root:∀z∈I,latticeDist o z≤d₀)(fits:d₀≤N)(rim:occupiedRim (boxAround o N)⊆B)(zero:φ 0=0)
    (sep:∀z∈I,∀j∈far (idx z),∀a∈Q (idx z),∀b∈Q j,2*r≤dist (equilateral a) (equilateral b))
    (collar:∀z∈I,∀y∈W,idx y∉far (idx z)→latticeDist z y≤M):
    let U:=thresholdBoard frame p v
    let pass:=fun z=>rootGuard U z B ∅
    let X:=k*∑z∈I,φ (k*((W.filter (fun y=>y∈sitePiece U z)).card:ℝ))
    let d:=physicalPairDiagram U W I idx Q G k B ∅
    let T:=k*((I.filter pass).card:ℝ)
    |X-min J (max 0 (pairAreaProbe far φ d))|≤ k*occupationError I p r s t v+
      (h+1/J)*T^2+((L*k)/(4*h))*occupationError W p r s t v+
      L*k^2*(nearRootPairs I W M (shortcutThresholdConfig p v)+nearRootPairs I W (d₀+N) (shortcutThresholdConfig p v)):=by
  intro U pass X d T
  let f:=fun z=>φ (k*((W.filter (fun y=>y∈sitePiece U z)).card:ℝ))
  let Y:=k*∑z∈I,if pass z then f z else 0
  have short (z:Site)(zi:z∈I)(miss:¬pass z):∀y∈sitePiece U z,latticeDist z y≤d₀+N:=by
    apply missed_rim_has_short_piece (root z zi) fits rim
    intro seen
    apply miss
    exact ⟨seen,fun ⟨_,_,bad⟩=>bad⟩
  have missing:=cost_of_missing_root_guard I W (shortcutThresholdConfig p v) U inter_subset_left pass (d₀+N)
    short k0 L0 φ zero lip
  have cmp:=signed_full_pair_budget (p:=p) W I inc idx Q G far B ∅ sp st room buf self small gate k0 L0 φ unit lip
    farB (by intro z zi a aa b bb;exact False.elim bb) sep collar
  change |X-Y|≤_ at missing
  change |Y-pairAreaProbe far φ d|≤_ at cmp
  have yg:0≤Y:=mul_nonneg k0 (Finset.sum_nonneg fun z _=>by split_ifs <;> first | exact (unit _).1 | exact le_rfl)
  have yt:Y≤T:=by
    dsimp only [Y,T]
    apply mul_le_mul_of_nonneg_left _ k0
    rw [←Finset.sum_filter]
    simpa only [Finset.sum_const, nsmul_eq_mul,Nat.cast_ofNat,mul_one] using
      Finset.sum_le_sum (s:=I.filter pass) (fun z _=>(unit (k*((W.filter (fun y=>y∈sitePiece U z)).card:ℝ))).2)
  have cap:=(one_sided_cap_price (y:=pairAreaProbe far φ d) yg jp).trans (add_le_add cmp
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ yg yt 2) jp.le))
  have young:=young_occupied_root (T:=T) (a:=L*k) (occupationError_nonneg W p r s t v) (mul_nonneg L0 k0) hp
  rw [mul_assoc L k (occupationError W p r s t v)] at young
  calc _≤|X-Y|+|Y-min J (max 0 (pairAreaProbe far φ d))|:=abs_sub_le .. 
       _≤_:=by rw [add_mul,one_div,mul_comm J⁻¹ (T^2),←div_eq_mul_inv,mul_add];linarith only [cap,missing,young]

#print axioms literal_capped_pair_price
end KiwiLean.R404.Triangular.RecordCross
end
