import KiwiLean.S0047.CriticalHookSlotCoefficients
import KiwiLean.S0047.CriticalHookPieriActual
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Specializing ordinary horizontal Pieri to a single box supplies the
genuine one-box induction on the skew multiplicities, with no residual
representation-theoretic hypothesis in that induction step. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl TauCeti Equiv Equiv.Perm Finset
noncomputable section
open scoped Classical

lemma rotate_one_block {r:ℕ} (a:PermN r) :
    liftZero a=finRotate (r+1)*finSumPerm a (1:PermN 1)*(finRotate (r+1))⁻¹ := by
  let k:=finRotate (r+1)
  have last : finSumPerm a (1:PermN 1) (Fin.last r)=Fin.last r := by
    change finSumPerm a (1:PermN 1) (Fin.natAdd r 0)=Fin.natAdd r 0
    rw [finSumPerm_apply_natAdd];rfl
  have rot (i:Fin r) : k i.castSucc=i.succ := finRotate_of_lt i.isLt
  have comm : k*finSumPerm a (1:PermN 1)=liftZero a*k := by
    ext x;refine Fin.lastCases (by simp [k,last,finRotate_last]) (fun i=>?_) x
    change k (finSumPerm a (1:PermN 1) (Fin.castAdd 1 i))=liftZero a (k i.castSucc)
    rw [finSumPerm_apply_castAdd,rot i,liftZero_succ]
    exact rot (a i)
  change liftZero a=k*_*k⁻¹
  rw [comm,mul_assoc,mul_inv_cancel,mul_one]

lemma interlaced_one_iff {p q:YoungDiagram} (deg:q.card=p.card+1) :
    q.InterlacedBy p ↔ p≤q := by
  rw [YoungDiagram.interlacedBy_iff,←geometric_interlace]
  constructor
  · exact fun h=>h.1
  · intro h
    obtain ⟨x,_,e⟩:=YoungGraph.one_more h deg
    refine ⟨h,?_⟩
    intro a ha na b hb nb _
    change a∈q.cells at ha;change b∈q.cells at hb
    rw [e,mem_insert] at ha hb
    exact (ha.resolve_right na).trans (hb.resolve_right nb).symm

theorem actual_one_box_irreps : OneBoxIrreps := by
  intro r p q
  let τ:=spechtRep (partitionTableau q)
  have pair (a:PermN r) :
      (spechtCharacter p).val a*(spechtCharacter q).val (liftZero a⁻¹)=
        ((spechtChar p a*spechtChar q (finSumPerm a (1:PermN 1)):ℤ):ℂ) := by
    have inv:liftZero a⁻¹=(liftZero a)⁻¹:=(firstFix r).map_inv a
    change (spechtRep (partitionTableau p)).character a*τ.character (liftZero a⁻¹)=_
    rw [inv,symmetric_char_inv,rotate_one_block,Representation.char_conj,Int.cast_mul,
      spechtChar_eq_word_character _ (partitionTableau p),spechtChar_eq_word_character _ (partitionTableau q)]
  have sum : (∑a:PermN r,spechtChar p a*spechtChar q (finSumPerm a (1:PermN 1)))=
      if partitionDiagram p≤partitionDiagram q then (r.factorial:ℤ) else 0 := by
    have E:=finite_block_pieri (r:=1) p q
    have af (a:PermN r) : (∑x:PermN 1,spechtChar p a*spechtChar q (finSumPerm a x))=
        spechtChar p a*spechtChar q (finSumPerm a (1:PermN 1)) := by
      rw [Finset.sum_eq_single 1]
      · intro x _ hn; exact (hn (Subsingleton.elim _ _)).elim
      · simp
    simp_rw [af] at E
    have h:(partitionDiagram q).card=(partitionDiagram p).card+1 := by rw [partitionDiagram_card,partitionDiagram_card]
    simpa [interlaced_one_iff h] using E
  change (Nat.card (PermN r):ℂ)⁻¹*(∑a:PermN r,(spechtCharacter p).val a*(spechtCharacter q).val (liftZero a⁻¹))=_
  simp_rw [pair]
  rw [←Int.cast_sum,sum,Nat.card_perm,Nat.card_fin]
  by_cases h:partitionDiagram p≤partitionDiagram q
  · simp [h,Nat.factorial_ne_zero]
  · simp [h]

theorem actual_skew_one_box (m:ℕ) : SkewBoxInduction m := isolated_induction_from_irreps actual_one_box_irreps m

theorem critical_from_ordinary_branch_alone {m:ℕ} (hm:8≤m)
    (decomp:∀r (hr:r<m),SkewBranchExpansion m r (level_bound (by omega) hr).le) :
    0<hookRank m (m-1) true ∧ 0<hookRank m (m-1) false :=
  critical_from_ordinary_and_one_box hm decomp (actual_hook_pieri (by omega)) (actual_skew_one_box m)

#print axioms actual_skew_one_box
#print axioms critical_from_ordinary_branch_alone
end
end KiwiLean.S0047.CriticalHook
