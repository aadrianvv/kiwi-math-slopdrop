import KiwiLean.R404.Dec23TrueMeshAreaRecovery
import KiwiLean.R404.Dec23TerminalBandRecovery
import KiwiLean.R404.Dec23SignedOccupationCost
/-! An actual weighted many-terminal observable. All large true signed
lattice components contribute; the Boolean read can include a zero-weight
outside rim. There is no area threshold discontinuity in the statistic. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal TerminalArea
open scoped ENNReal symmDiff Classical
variable {ι:Type*} [Fintype ι]

def pieceWeight (k:ℝ)(W:Finset Site)(U:Set Site)(x:Site):ℝ:=
  k*((W.filter (fun z=>z∈sitePiece U x)).card:ℝ)

theorem occupationError_nonneg (W:Finset Site)(p:Icc (0:ℝ) 1)(r:ℝ)(s t:ℕ)(v:ArmLabels):
    0≤occupationError W p r s t v:=by
  have H (E:Set ArmLabels):0≤E.indicator (fun _=>(1:ℝ)) v:=Set.indicator_nonneg (fun _ _=>zero_le_one) _
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _=>H _) (Finset.sum_nonneg fun _ _=>H _))
    (Finset.sum_nonneg fun _ _=>H _)

theorem physical_weighted_terminal_read (W I A:Finset Site)(iW:I⊆W)
    (idx:Site→ι)(Q:ι→Set Site)(G:Site→Prop)(keep:Finset ι→Bool)
    {frame:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}{s t:ℕ}{r k u ρ L B:ℝ}
    (k0:0≤k)(sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (buf:∀z∈W,cellBuffer frame z r)(large:∀x∈A,pieceSpans (thresholdBoard frame p v) x (2*r))
    (distinct:∀x∈A,∀y∈A,x≠y→¬Walk (thresholdBoard frame p v) x y)
    (self:∀z∈W,z∈Q (idx z))(small:∀z∈W,Q (idx z)⊆boxAround z (s-1))
    (gate:∀z∈W,(v∈siteArmFlag critical r z→G z) ∧ (G z→v∈siteArmFlag critical (r/2) z))
    (φ:ℝ→ℝ)(L0:0≤L)(B0:0≤B)(zero:∀r:ℝ,r≤ρ→φ r=0)
    (bound:∀r:ℝ,|φ r|≤B)(lip:∀r s:ℝ,|φ r-φ s|≤L*|r-s|)
    (safe:2*(k*occupationError W p r s t v)<u)(away:u+k*occupationError W p r s t v≤ρ):
    let U:=thresholdBoard frame p v
    let sig:=terminalSignature U Q
    let m:=pieceWeight k W U
    let w:=fun x=>if keep (sig x) then pieceWeight k I U x else 0
    let P:=fun S=>k*cellSignatureMass W idx G S
    let V:=fun S=>if keep S then k*cellSignatureMass I idx G S else 0
    let e:=k*occupationError W p r s t v
    let d:=k*occupationError I p r s t v
    |(∑x∈A,w x*φ (m x))-(∑S∈maximalFamily A sig,V S*φ (P S))|≤
      (∑x∈A,w x)*(L*e)+(∑x∈A,m x)/(u-e)*(d*B):=by
  let U:=thresholdBoard frame p v
  let sig:=terminalSignature U Q
  have close (J:Finset Site)(inc:J⊆W){x:Site}(hx:x∈A):
      |pieceWeight k J U x-k*cellSignatureMass J idx G (sig x)|≤k*occupationError J p r s t v:=by
    rw [pieceWeight,←mul_sub,abs_mul,abs_of_nonneg k0]
    exact mul_le_mul_of_nonneg_left (signed_mesh_component_count J idx Q G sp st room (fun z hz=>buf z (inc hz))
      (large x hx) (fun z hz=>self z (inc hz)) (fun z hz=>small z (inc hz)) (fun z hz=>gate z (inc hz))) k0
  have nonneg (J:Finset Site)(x:Site):0≤pieceWeight k J U x:=mul_nonneg k0 (Nat.cast_nonneg _)
  have shadow (x:Site)(hx:x∈A)(y:Site)(hy:y∈A)(ne:x≠y)(nest:sig x⊆sig y):
      pieceWeight k W U x≤k*occupationError W p r s t v:=by
    apply mul_le_mul_of_nonneg_left _ k0
    apply nested_cells_charge_mass W sp st room buf (large x hx) (large y hy) (distinct x hx y hy ne) G gate
    intro z wz mem
    have H:idx z∈sig x:=mem_terminalSignature.mpr ⟨z,mem,self z wz⟩
    obtain ⟨a,ma,qa⟩:=mem_terminalSignature.mp (nest H)
    exact ⟨a,ma,small z wz qa⟩
  apply weighted_band_from_boolean_reads A sig _ _ _ _ φ (mul_nonneg k0 (occupationError_nonneg ..))
     (mul_nonneg k0 (occupationError_nonneg ..)) L0 B0 safe away zero bound lip (fun a _=>nonneg W a) _ (fun a ha=>close W Finset.Subset.rfl ha) _ shadow
  · intro a _
    split <;> first | exact nonneg I a | exact le_rfl
  · intro a ha
    change |(if keep (sig a) then pieceWeight k I U a else 0)-(if keep (sig a) then k*cellSignatureMass I idx G (sig a) else 0)|≤k*occupationError I p r s t v
    by_cases ok:keep (sig a)=true
    · rw [ite_eq_left ok,ite_eq_left ok]
      exact close I iW ha
    · rw [ite_eq_right ok,ite_eq_right ok,sub_self,abs_zero]
      exact mul_nonneg k0 (occupationError_nonneg ..)

#print axioms occupationError_nonneg
#print axioms physical_weighted_terminal_read
end KiwiLean.R404.Triangular.RecordCross
end
