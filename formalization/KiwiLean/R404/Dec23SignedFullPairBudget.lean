import KiwiLean.R404.Dec23PairRootMoments
import KiwiLean.R404.Dec23PhysicalPairDiagram
/-! Global native error budget of the *pair-only* signed area diagram.
The three true discrepancy events are counted once; the collar is charged
only for actual connected ordered pairs. No continuity of a moving area,
signed point-process convergence, or numerical cluster count is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical
variable {ι:Type*} [Fintype ι]

theorem signed_full_pair_budget (W I:Finset Site)(inc:I⊆W)(idx:Site→ι)(Q:ι→Set Site)(G:Site→Prop)(far:ι→Finset ι)(B O:Set Site)
    {frame:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}{s t M:ℕ}{r k L:ℝ}
    (sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (buf:∀y∈W,cellBuffer frame y r)(self:∀y∈W,y∈Q (idx y))
    (small:∀y∈W,Q (idx y)⊆boxAround y (s-1))
    (gate:∀y∈W,(v∈siteArmFlag critical r y→G y) ∧ (G y→v∈siteArmFlag critical (r/2) y))
    (k0:0≤k)(L0:0≤L)(φ:ℝ→ℝ)(unit:∀a,0≤φ a ∧ φ a≤1)(lip:∀a b,|φ a-φ b|≤L*|a-b|)
    (farB:∀z∈I,∀a∈Q (idx z),∀b∈B,2*r≤dist (equilateral a) (equilateral b))
    (farO:∀z∈I,∀a∈Q (idx z),∀b∈O,2*r≤dist (equilateral a) (equilateral b))
    (sep:∀z∈I,∀j∈far (idx z),∀a∈Q (idx z),∀b∈Q j,2*r≤dist (equilateral a) (equilateral b))
    (collar:∀z∈I,∀y∈W,idx y∉far (idx z)→latticeDist z y≤M):
    let U:=thresholdBoard frame p v
    let pass:=fun z=>rootGuard U z B O
    let X:=k*∑z∈I,if pass z then φ (k*((W.filter (fun y=>y∈sitePiece U z)).card:ℝ)) else 0
    let d:=physicalPairDiagram U W I idx Q G k B O
    let T:=k*((I.filter pass).card:ℝ)
    |X-pairAreaProbe far φ d|≤ k*occupationError I p r s t v+
      T*min 1 (L*(k*occupationError W p r s t v))+
      L*k^2*nearRootPairs I W M (shortcutThresholdConfig p v):=by
  intro U pass X d T
  let A:=fun z=>if pass z then φ (k*((W.filter (fun y=>y∈sitePiece U z)).card:ℝ)) else 0
  let H:=fun z=>if G z ∧ pairGuard U (Q (idx z)) B O then
      φ (k*cellSignatureMass W idx G (farPairSignature U (Q (idx z)) Q (far (idx z)))) else 0
  let bad:=fun z=>if cleanArmSite p r s t v z then (0:ℝ) else 1
  let m:=min 1 (L*k*occupationError W p r s t v)
  let near:=fun z=>((W.filter (fun y=>idx y∉far (idx z) ∧ y∈sitePiece U z)).card:ℝ)
  have bound (z:Site)(hz:z∈I):|A z-H z|≤bad z+(if pass z then m else 0)+L*k*near z:=
    paired_root_probe W idx Q G (far (idx z)) B O sp st room buf self small gate (inc hz) k0 L0 φ unit lip
      (farB z hz) (farO z hz) (sep z hz)
  have failures:(∑z∈I,bad z)≤occupationError I p r s t v:=by
    have eq:(∑z∈I,bad z)=((I.filter (fun z=>¬cleanArmSite p r s t v z)).card:ℝ):=by
      calc _=∑z∈I,if ¬cleanArmSite p r s t v z then (1:ℝ) else 0:=by
              apply Finset.sum_congr rfl;intro z _;unfold bad;split <;> simp_all
           _=_:=by rw [←Finset.sum_filter];simp
    rw [eq];exact bad_anchor_count ..
  have nod: (∑z∈I,if pass z then m else 0)=((I.filter pass).card:ℝ)*m:=by rw [←Finset.sum_filter];simp
  have farCost:(∑z∈I,near z)≤nearRootPairs I W M (shortcutThresholdConfig p v):=
    short_root_mass_sum I W (shortcutThresholdConfig p v) U inter_subset_left idx far M collar
  have D:pairAreaProbe far φ d=k*∑z∈I,H z:=by
    change pairAreaProbe far φ (physicalPairDiagram U W I idx Q G k B O)=_
    rw [finite_pair_probe]
    apply congrArg (fun a:ℝ=>k*a)
    apply Finset.sum_congr rfl
    intro z _
    by_cases h:G z ∧ terminalPair U (Q (idx z)) B ∧ ¬terminalPair U (Q (idx z)) O <;> simp [H,pairGuard,h]
  rw [D]
  change |k*(∑z∈I,A z)-k*(∑z∈I,H z)|≤_
  rw [←mul_sub,abs_mul,abs_of_nonneg k0,←Finset.sum_sub_distrib]
  calc _≤k*∑z∈I,|A z-H z|:=mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) k0
       _≤k*∑z∈I,(bad z+(if pass z then m else 0)+L*k*near z):=mul_le_mul_of_nonneg_left (Finset.sum_le_sum bound) k0
       _=k*((∑z∈I,bad z)+((I.filter pass).card:ℝ)*m+(L*k)*(∑z∈I,near z)):=by
         rw [Finset.sum_add_distrib,Finset.sum_add_distrib,nod,Finset.mul_sum]
       _≤k*(occupationError I p r s t v+((I.filter pass).card:ℝ)*m+(L*k)*nearRootPairs I W M (shortcutThresholdConfig p v)):=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add failures le_rfl) (mul_le_mul_of_nonneg_left farCost (mul_nonneg L0 k0))) k0
       _= _:=by dsimp only [T,m];rw [mul_assoc L k (occupationError W p r s t v)];ring

#print axioms signed_full_pair_budget
end KiwiLean.R404.Triangular.RecordCross
end

