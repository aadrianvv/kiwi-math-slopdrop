import KiwiLean.R412.SearchTerminalKeys
import KiwiLean.R412.SearchTerminalCutCosts

/-! Quadratic bit-charge of the distinct binary-key sort. The width
is the maximum input word width, not the numerical key magnitude. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork

theorem wordLT_work (a b : Word) (W : ℕ) (ha : a.length≤W) (hb : b.length≤W) :
    (wordLT a b).2≤2+20*W := by
  have E:=(ripple_size nextBorrow (max a.length b.length) a b false).2
  change (subtract a b).2=1+20*max a.length b.length at E
  change (subtract a b).2+1≤_
  have h : max a.length b.length≤W:=max_le ha hb
  omega

theorem insertKey_work (a : Word) (xs : List Word) (W : ℕ)
    (ha : a.length≤W) (hs : ∀ b∈xs,b.length≤W) :
    (insertKey a xs).1.length≤xs.length+1 ∧
    (∀ b∈(insertKey a xs).1,b.length≤W) ∧
    (insertKey a xs).2≤1+xs.length*(40*W+6) := by
  induction xs with
  | nil=>simp [insertKey,ha]
  | cons b r ih=>
    have hb:=hs b (List.mem_cons_self ..)
    have hr : ∀ c∈r,c.length≤W:=fun c hc=>hs c (List.mem_cons_of_mem _ hc)
    obtain ⟨len,mem,cost⟩:=ih hr
    have H:=wordLT_work a b W ha hb
    have K:=wordLT_work b a W hb ha
    unfold insertKey
    dsimp only
    split
    · refine ⟨by simp,?_,?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl|hc
        · exact ha
        · exact hs c hc
      · rw [List.length_cons,Nat.succ_mul];omega
    · split
      · refine ⟨?_,?_,?_⟩
        · simp only [List.length_cons];omega
        · intro c hc
          rcases List.mem_cons.mp hc with rfl|hc
          · exact hb
          · exact mem c hc
        · rw [List.length_cons,Nat.succ_mul];omega
      · refine ⟨by simp,hs,?_⟩
        rw [List.length_cons,Nat.succ_mul];omega

theorem sortedKeys_work (xs : List Word) (W : ℕ)
    (hw : ∀ b∈xs,b.length≤W) :
    (sortedKeys xs).1.length≤xs.length ∧
    (∀ b∈(sortedKeys xs).1,b.length≤W) ∧
    (sortedKeys xs).2≤1+xs.length*(2+xs.length*(40*W+6)) := by
  induction xs with
  | nil=>simp [sortedKeys]
  | cons x r ih=>
    have hx:=hw x (List.mem_cons_self ..)
    obtain ⟨len,mem,cost⟩:=ih (fun b hb=>hw b (List.mem_cons_of_mem _ hb))
    obtain ⟨L,M,C⟩:=insertKey_work x (sortedKeys r).1 W hx mem
    unfold sortedKeys
    dsimp only
    refine ⟨L.trans (Nat.add_le_add_right len 1),M,?_⟩
    have C' : (insertKey x (sortedKeys r).1).2≤1+r.length*(40*W+6):=C.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) 1)
    rw [List.length_cons]
    have H : r.length*(40*W+6)≤(r.length+1)*(40*W+6):=Nat.mul_le_mul_right _ (Nat.le_succ _)
    have E : r.length*(2+r.length*(40*W+6))≤r.length*(2+(r.length+1)*(40*W+6)):=Nat.mul_le_mul_left _ (Nat.add_le_add_left H 2)
    rw [Nat.succ_mul]
    omega

#print axioms insertKey_work
#print axioms sortedKeys_work
end KiwiLean.R412.BitWork
