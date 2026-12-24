import KiwiLean.S0047.CriticalHookSlotReciprocity
import KiwiLean.S0047.CriticalHookExactReduction

/-! Transfer from ordinary one-box restriction of irreducible characters to
the literal isolated-box coefficient vector, using the proved coset action
rather than postulating branching of skew Specht modules. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset YoungGraph
noncomputable section
open scoped Classical

lemma outgoing_rank {r:ℕ} {V W:Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (ρ:Representation ℂ (PermN r) V) (σ:Representation ℂ (PermN r) W) :
    (Module.finrank ℂ (Representation.IntertwiningMap ρ σ):ℂ)=charFunctional σ.character ρ.character := by
  let : Invertible (Nat.card (PermN r):ℂ):=invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [←Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  change _=(Nat.card (PermN r):ℂ)⁻¹*(∑g,ρ.character g*σ.character g⁻¹)
  simp_rw [symmetric_char_inv];congr 1
  apply Finset.sum_congr rfl;intro g _;exact mul_comm _ _

lemma expand_test {n:ℕ} (f:PermN n→ℂ) (F:classFunctions n) : charFunctional f F.val =
    ∑b:Nat.Partition n,charFunctional (spechtCharacter b).val F.val*charFunctional f (spechtCharacter b).val := by
  have B : F ∈ Submodule.span ℂ (Set.range (spechtCharacter (n:=n))) := by
    rw [spechtCharacter_span];trivial
  induction B using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q,rfl⟩:=hx
    simp [spechtCharacter_orthonormal]
  | zero=>simp
  | add x y _ _ ix iy =>
    simpa only [Submodule.coe_add,map_add,add_mul,Finset.sum_add_distrib] using congrArg₂ (·+·) ix iy
  | smul a x _ ix =>
    simpa only [Submodule.coe_smul,map_smul,smul_eq_mul,←Finset.mul_sum,mul_assoc]
      using congrArg (a*·) ix

/-- This assumption is only the ordinary `S_r ⊂ S_(r+1)` branching of
ordinary irreducibles, not an asserted rule for any skew representation. -/
def OneBoxIrreps : Prop := ∀(r:ℕ)(b:Nat.Partition r)(q:Nat.Partition (r+1)),
  charFunctional (fun a:PermN r=>(spechtCharacter q).val (liftZero a)) (spechtCharacter b).val =
    if partitionDiagram b ≤ partitionDiagram q then (1:ℂ) else 0

lemma slot_coeff_rule (B:OneBoxIrreps) {m r:ℕ} (p:Level m r) (q:Level m (r+1)) (h:Link p q)
    (γ:Nat.Partition (r+1)) : skewWeight q γ =
       ∑β:Nat.Partition r,if partitionDiagram β≤partitionDiagram γ then skewWeight p β else 0 := by
  let t:=skewEnumeration p
  let τ:=spechtRep (partitionTableau γ)
  let f:PermN r→ℂ:=fun a=>(spechtCharacter γ).val (liftZero a)
  obtain ⟨s,tail,row,col⟩:=adapted_enumeration p q t h
  have rr:skewWeight q γ=Module.finrank ℂ (Representation.IntertwiningMap (skewSpecht t).toRepresentation (τ.comp (firstFix r))) := by
    change Module.finrank ℂ (Representation.IntertwiningMap (skewSpecht (skewEnumeration q)).toRepresentation τ)=_
    rw [skewSpecht_eq (skewEnumeration q) s]; exact isolated_frobenius t s tail row col τ
  let F : classFunctions r := ⟨(skewSpecht t).toRepresentation.character,char_mem_classFunctions _⟩
  have old (β:Nat.Partition r) : charFunctional (spechtCharacter β).val F.val = (skewWeight p β:ℂ) :=
    (outgoing_rank (skewSpecht t).toRepresentation (spechtRep (partitionTableau β))).symm
  have e : (skewWeight q γ:ℂ)=∑β:Nat.Partition r,if partitionDiagram β≤partitionDiagram γ then (skewWeight p β:ℂ) else 0 := by
    rw [rr,outgoing_rank];change charFunctional f F.val=_
    rw [expand_test f F];apply Finset.sum_congr rfl;intro β _
    rw [old];change _*charFunctional (fun a:PermN r=>(spechtCharacter γ).val (liftZero a)) _=_
    rw [B r β γ];split <;> simp
  exact_mod_cast e

lemma coeff_up_at {r:ℕ} (f:Nat.Partition r→ℕ) (y:YoungDiagram) :
    (U (coeffVec f)) y=∑β:Nat.Partition r,if y∈upNeighbors (partitionDiagram β) then f β else 0 := by
  unfold coeffVec
  rw [map_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl;intro β _
  simp only [map_nsmul,Finsupp.smul_apply,U,branch_atom,collect_apply,nsmul_eq_mul]
  split <;> simp

lemma coeff_zero_wrong_degree {r:ℕ} (f:Nat.Partition r→ℕ) {y:YoungDiagram} (ne:y.card≠r) :
    coeffVec f y=0 := by
  unfold coeffVec
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero;intro β _
  have E:partitionDiagram β≠y:=fun h=>ne (h ▸ partitionDiagram_card β)
  simp [atom,Finsupp.smul_single,Ne.symm E]

theorem isolated_induction_from_irreps (B:OneBoxIrreps) (m:ℕ) : SkewBoxInduction m := by
  intro r _ p q h
  rw [retainedVector_eq,retainedVector_eq]
  ext y
  rw [coeff_up_at]
  by_cases deg:y.card=r+1
  · let γ:=y.toPartition deg
    have e:partitionDiagram γ=y:=YoungDiagram.ofPartition_toPartition deg
    rw [←e,coeffVec_value]
    simpa only [mem_up,partitionDiagram_card,true_and,and_true] using slot_coeff_rule B p q h γ
  · rw [coeff_zero_wrong_degree _ deg]
    symm;apply Finset.sum_eq_zero;intro β _
    have absent:y∉upNeighbors (partitionDiagram β) := by
      rw [mem_up,partitionDiagram_card];simp [deg]
    simp [absent]

#print axioms isolated_induction_from_irreps
end
end KiwiLean.S0047.CriticalHook
