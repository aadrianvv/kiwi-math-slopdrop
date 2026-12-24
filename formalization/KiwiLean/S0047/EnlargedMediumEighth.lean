import KiwiLean.S0047.EnlargedHighTarget
import KiwiLean.S0047.EnlargedMediumArithmetic

/-! The eighth *actual* column height; replacing it throughout by
the crude envelope gives a false cut at small indices. -/
namespace KiwiLean.S0047.ShortTail.Medium
noncomputable section
open OAI.Saxl Greedy

lemma eight_point (l:List ℕ) (ord:l.Pairwise (·≥·)) (h:8≤l.length) :
    ∃q, (∀x∈l.take 8,q≤x) ∧ (∀x∈l.drop 8,x≤q) ∧ 8*q≤(l.take 8).sum:=by
  let q:=l[7]'(by omega)
  have f:=List.pairwise_iff_getElem.mp ord
  have P:∀x∈l.take 8,q≤x:=by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=List.mem_take_iff_getElem.mp hx
    rcases Nat.eq_or_lt_of_le (by omega:i≤7) with rfl|ilt
    · exact le_rfl
    · exact f i 7 (by omega) (by omega) ilt
  have T:∀x∈l.drop 8,x≤q:=by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=List.mem_drop_iff_getElem.mp hx
    exact f 7 (8+i) (by omega) (by omega) (by omega)
  have E: (l.take 8).length*q≤(l.take 8).sum := by
    have H (s:List ℕ) (v:∀x∈s,q≤x) : s.length*q≤s.sum:=by
      induction s with
      | nil=>simp
      | cons a t IH=>
        have A:=v a (by simp);have B:=IH (fun x z=>v x (List.mem_cons_of_mem _ z))
        simp only [List.length_cons,List.sum_cons,Nat.add_one_mul];omega
    exact H _ P
  rw [List.length_take_of_le h] at E
  exact ⟨q,P,T,E⟩

lemma dense_eight {m r:ℕ} (μ:YoungDiagram) (lo:22≤m)
    (area:μ.card=(staircase m).card+2*r) (high:(μ.transpose.rowLens.take 8).sum≤2*r+43) :
    8≤μ.transpose.rowLens.length:=by
  by_contra! h
  have L:=List.take_of_length_le (l:=μ.transpose.rowLens) (show μ.transpose.rowLens.length≤8 by omega)
  rw [L,μ.transpose.sum_rowLens_eq_card,YoungDiagram.card_transpose] at high
  have s:=staircase_card_double m
  have mul:=Nat.mul_le_mul lo (by omega:23≤m+1)
  nlinarith only [area,high,s,mul]

lemma deleted_cost (r:ℕ) (l:List ℕ) {q:ℕ} (s:∀x∈l,x≤q) :
    deleted r l≤q ∧ deleted r l≤r%2*q ∧ ∀x∈skipColumn l (paritySkip r),x≤q:=by
  by_cases odd:r%2=1
  · cases l with
    | nil=>simp [deleted,paritySkip,skipColumn,odd]
    | cons h l=>simp only [deleted,paritySkip,skipColumn,odd,ite_true,Option.elim_some,List.eraseIdx_zero,List.headD_cons,one_mul];exact ⟨s _ (by simp),s _ (by simp),fun x h=>s _ (List.mem_cons_of_mem _ h)⟩
  · simpa [paritySkip,skipColumn,deleted,odd] using s

#print axioms dense_eight
end
end KiwiLean.S0047.ShortTail.Medium
