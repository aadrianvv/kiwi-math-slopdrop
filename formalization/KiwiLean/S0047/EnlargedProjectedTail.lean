import KiwiLean.S0047.EnlargedPairedTail
import KiwiLean.S0047.BalancedArmTransferCore

/-! An actual ordinary constituent of the small square with the precise
column allocation required by the projected bottom packet, valid uniformly
over every antitone clipped tail in the index-specific and all-index proofs. -/
namespace KiwiLean.S0047.Shape.ArmPacket
open OAI.Saxl ShortTail
noncomputable section

def tailDiagram (q:List ℕ) := four (q.count 1) (q.count 2) (q.count 3) (q.count 4)

private lemma four_count_sum (q:List ℕ) (le4:∀i∈q,i≤4) :
    size (q.count 1) (q.count 2) (q.count 3) (q.count 4)=q.sum := by
  induction q with
  | nil=>simp [size]
  | cons i q ih=>
    have h:=le4 i (by simp)
    have I:=ih (fun j z=>le4 j (List.mem_cons_of_mem _ z))
    unfold size at I ⊢
    interval_cases i <;>simp [I] <;>omega

theorem arm_of_load (seeds:ShortArmSeeds) (q : List ℕ) {r : ℕ} (E : q.sum=r)
    (B : ∀i∈q,i≤4) (P : r%2=1 ∨ ∀j,0<j→q.count j%2=0) :
    (tailDiagram q).card=r ∧ SomeSign (armShape (r/2) (1+r%2)) (tailDiagram q) :=by
  have N: size (q.count 1) (q.count 2) (q.count 3) (q.count 4)=r:=(four_count_sum q B).trans E
  refine ⟨(four_card _ _ _ _).trans N,?_⟩
  have X:=admissible_good_of seeds (q.count 1) (q.count 2) (q.count 3) (q.count 4) (by
    rcases P with O|Z
    · exact Or.inl (N.symm ▸ O)
    · exact Or.inr ⟨Z 1 (by decide),Z 2 (by decide),Z 3 (by decide),Z 4 (by decide)⟩)
  change SomeSign (balance (size _ _ _ _)) (tailDiagram q) at X
  rw [actual_arm_eq,←N];exact X

theorem projected_short_tail (seeds:ShortArmSeeds) (h : List ℕ) (r : ℕ) (ord:h.Pairwise (·≥·))
    (cap:∀i∈h,i≤4) (room:if r%2=1 then r≤h.sum else r+4≤h.sum) :
    ∃ q : List ℕ, Fits q h ∧ q.sum=r ∧ (tailDiagram q).card=r ∧
      (∀i∈q,i≤4) ∧ (r%2=1 ∨ ∀j,0<j→q.count j%2=0) ∧
      SomeSign (armShape (r/2) (1+r%2)) (tailDiagram q) :=by
  obtain ⟨q,F,E,B,P⟩:=admissible_load h r ord cap room
  obtain ⟨size,occ⟩:=arm_of_load seeds q E B P
  exact ⟨q,F,E,size,B,P,occ⟩

#print axioms arm_of_load
#print axioms projected_short_tail
end
end KiwiLean.S0047.Shape.ArmPacket
