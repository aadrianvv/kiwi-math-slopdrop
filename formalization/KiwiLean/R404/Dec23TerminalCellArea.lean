import KiwiLean.R404.Dec23FixedCellArmGate
import KiwiLean.R404.Dec23SignedComponentCount
/-! Fixed terminal mesh. The measured critical cell weights are individual
fixed-cell observables. Adding those for precisely the cells touched by one
moving unweighted component approximates its actual mass with the same
random error, simultaneously for *all* large components of either sign. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical
variable {ι:Type*} [Fintype ι]

def terminalSignature (U:Set Site)(Q:ι→Set Site)(x:Site):Finset ι:=
  Finset.univ.filter fun i=>∃y∈sitePiece U x,y∈Q i

theorem mem_terminalSignature {U:Set Site}{Q:ι→Set Site}{x:Site}{i:ι}:
    i∈terminalSignature U Q x ↔ ∃y∈sitePiece U x,y∈Q i:=by simp [terminalSignature]

def criticalCellWeight (W:Finset Site)(idx:Site→ι)(G:Site→Prop)(i:ι):ℝ:=
  ∑z∈W,if idx z=i ∧ G z then 1 else 0

def cellSignatureMass (W:Finset Site)(idx:Site→ι)(G:Site→Prop)(S:Finset ι):ℝ:=
  ∑i∈S,criticalCellWeight W idx G i

omit [Fintype ι] in
theorem cellSignatureMass_eq_count (W:Finset Site)(idx:Site→ι)(G:Site→Prop)(S:Finset ι):
    cellSignatureMass W idx G S=((W.filter (fun z=>idx z∈S ∧ G z)).card:ℝ):=by
  classical
  unfold cellSignatureMass criticalCellWeight
  rw [Finset.sum_comm]
  have C:((W.filter (fun z=>idx z∈S ∧ G z)).card:ℝ)=
      ∑z∈W,if idx z∈S ∧ G z then (1:ℝ) else 0:=by
    rw [←Finset.sum_filter];simp
  rw [C];apply Finset.sum_congr rfl
  intro z _
  by_cases g:G z <;> simp [g]

theorem signed_mesh_component_count (W:Finset Site)(idx:Site→ι)(Q:ι→Set Site)(G:Site→Prop)
    {frame:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}{x:Site}{s t:ℕ}{r:ℝ}
    (sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (buf:∀z∈W,cellBuffer frame z r)(large:pieceSpans (thresholdBoard frame p v) x (2*r))
    (self:∀z∈W,z∈Q (idx z))(small:∀z∈W,Q (idx z)⊆boxAround z (s-1))
    (gate:∀z∈W,(v∈siteArmFlag critical r z→G z) ∧ (G z→v∈siteArmFlag critical (r/2) z)):
    |((W.filter (fun z=>z∈sitePiece (thresholdBoard frame p v) x)).card:ℝ)-
      cellSignatureMass W idx G (terminalSignature (thresholdBoard frame p v) Q x)|≤
      flippedSiteCount W p critical r v + flippedSiteCount W p critical (r/2) v + crowdedSiteCount W p s t v:=by
  let U:=thresholdBoard frame p v
  let A:=sitePiece U x
  let B:=fun z=>idx z∈terminalSignature U Q x ∧ G z
  have count (S:Site→Prop)[DecidablePred S]:((W.filter S).card:ℝ)=∑z∈W,if S z then (1:ℝ) else 0:=by
    rw [←Finset.sum_filter];simp
  rw [cellSignatureMass_eq_count,count,count,←Finset.sum_sub_distrib]
  unfold flippedSiteCount crowdedSiteCount
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z wz=>?_ )
  have both:=two_sign_gate_assignment sp st room (buf z wz) large (gate z wz)
  let I:=fun E:Set ArmLabels=>E.indicator (fun _=>(1:ℝ)) v
  have nn (E:Set ArmLabels):0≤I E:=Set.indicator_nonneg (fun _ _=>zero_le_one) _
  change |(if z∈A then (1:ℝ) else 0)-(if B z then 1 else 0)|≤I (flippedArmFlag p critical r z)+I (flippedArmFlag p critical (r/2) z)+I (shiftedCrowdFlag p s t z)
  by_cases a:z∈A <;> by_cases b:B z
  · simp only [a,b,ite_true,sub_self,abs_zero];exact add_nonneg (add_nonneg (nn _) (nn _)) (nn _)
  · have seen:idx z∈terminalSignature U Q x:=mem_terminalSignature.mpr ⟨z,a,self z wz⟩
    have err:=both.1 ⟨a,fun h=>b ⟨seen,h.1⟩⟩
    have one:I (flippedArmFlag p critical r z)=1:=Set.indicator_of_mem err _
    simp only [a,b,ite_true,ite_false,sub_zero,abs_one,one]
    linarith only [nn (flippedArmFlag p critical (r/2) z),nn (shiftedCrowdFlag p s t z)]
  · obtain ⟨y,Y,cell⟩:=mem_terminalSignature.mp b.1
    have bad:=both.2 ⟨⟨b.2,y,Y,small z wz cell⟩,a⟩
    simp only [a,b,ite_true,ite_false,zero_sub,abs_neg,abs_one]
    rcases bad with bad|bad
    · have one:I (flippedArmFlag p critical (r/2) z)=1:=Set.indicator_of_mem bad _
      linarith only [one,nn (flippedArmFlag p critical r z),nn (shiftedCrowdFlag p s t z)]
    · have one:I (shiftedCrowdFlag p s t z)=1:=Set.indicator_of_mem (crowd_to_shifted_labels bad) _
      linarith only [one,nn (flippedArmFlag p critical r z),nn (flippedArmFlag p critical (r/2) z)]
  · simp only [a,b,ite_false,sub_self,abs_zero];exact add_nonneg (add_nonneg (nn _) (nn _)) (nn _)

#print axioms cellSignatureMass_eq_count
#print axioms signed_mesh_component_count
end KiwiLean.R404.Triangular.RecordCross
end
