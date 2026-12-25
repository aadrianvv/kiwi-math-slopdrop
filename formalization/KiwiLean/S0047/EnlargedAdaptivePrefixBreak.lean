import KiwiLean.S0047.EnlargedAdaptivePrefixGeometry
/-! An actual split at the last two leading columns. When no loan is
needed the last columns remain in the head. Nothing is reordered. -/
namespace KiwiLean.S0047.Adaptive
noncomputable section
open OAI.Saxl

private lemma first_two (l:List ℕ) (H:2≤l.length):∃a b v,l=a::b::v:=by
  cases l with
  | nil=>simp at H
  | cons a t=>cases t with
    | nil=>simp at H
    | cons b v=>exact ⟨a,b,v,rfl⟩

theorem actual_prefix_break_at (μ:YoungDiagram) {j S:ℕ} (jp:2≤j)
    (bound:rowPrefix μ.transpose j≤S) (big:S<μ.card)
    (H:(2,0)∈μ) (N:(1,1)∈μ):
    let l:=μ.transpose.rowLens
    ∃q u,q=μ.colLen (j-1) ∧ 0<q ∧ j*q≤S ∧ q≤u ∧ u+(j-1)*q≤S ∧
      (∀x∈l.drop j,x≤q) ∧ (∀x∈l.take j,q≤x) ∧
      ∀a:ℕ,(a=0 ∨ 4≤j)→∃h₁ h₂ mid,
        l.take j=(h₁::h₂::mid)++(if a=0 then [] else [u,q]) ∧
        mid.length=j-2-(if a=0 then 0 else 2) ∧ 3≤h₁ ∧ 2≤h₂:=by
  let l:=μ.transpose.rowLens
  let p:=l.take j
  have E:l.sum=μ.card:=by rw [YoungDiagram.sum_rowLens_eq_card,YoungDiagram.card_transpose]
  have F:(l.take j).sum≤S:=by rwa [Marked.sum_take_rows]
  have len:j≤l.length:=by by_contra! h;rw [List.take_of_length_le (by omega)] at F;omega
  have i:j-1<l.length:=by omega
  have i':j-2<l.length:=by omega
  let q:=l[j-1]'i;let u:=l[j-2]'i'
  have pair:l.Pairwise (·≥·):=μ.transpose.rowLens_sorted.pairwise
  have ord:=List.pairwise_iff_getElem.mp pair
  have floor:∀x∈p,q≤x:=by
    intro x hx;obtain ⟨k,hk,rfl⟩:=List.mem_take_iff_getElem.mp hx
    by_cases eq:k=j-1
    · simp [eq,q]
    · exact ord k (j-1) (by omega) i (by omega)
  have tail:∀x∈l.drop j,x≤q:=by
    intro x hx;obtain ⟨k,hk,rfl⟩:=List.mem_drop_iff_getElem.mp hx
    exact ord (j-1) (j+k) i (by omega) (by omega)
  have pl:p.length=j:=List.length_take_of_le len
  have f:=floor_sum p q floor
  have U:u∈p:=List.mem_take_iff_getElem.mpr ⟨j-2,by omega,rfl⟩
  have b:=one_full p floor U
  rw [pl] at f b
  refine ⟨q,u,by simp [q,l,YoungDiagram.get_rowLens],μ.transpose.pos_of_mem_rowLens q (List.getElem_mem i),f.trans F,
    floor _ U,by change p.sum≤S at F;omega,tail,floor,?_⟩
  intro a allowed
  let k:=if a=0 then j else j-2
  have K:2≤k:=by dsimp only [k];split <;>omega
  have J:k≤j:=by dsimp only [k];split <;>omega
  have leap:(l.take k)++(if a=0 then [] else [u,q])=p:=by
    by_cases z:a=0
    · simp [k,z,p]
    · change l.take (if a=0 then j else j-2)++(if a=0 then [] else [u,q])=l.take j
      simp only [ite_eq_right z]
      have m1:=List.take_succ_eq_append_getElem (l:=l) i'
      have m2:=List.take_succ_eq_append_getElem (l:=l) i
      rw [show j-2+1=j-1 by omega] at m1
      rw [show j-1+1=j by omega,m1] at m2
      simpa only [u,q,List.append_assoc,List.singleton_append] using m2.symm
  have L:(l.take k).length=k:=List.length_take_of_le (J.trans len)
  obtain ⟨c,e,t,equal⟩:=first_two (l.take k) (by omega)
  have ind0:(l.take k)[0]'(by omega)=l[0]'(by omega):=by simp
  have ind1:(l.take k)[1]'(by omega)=l[1]'(by omega):=by simp
  simp only [equal,List.getElem_cons_zero,List.getElem_cons_succ] at ind0 ind1
  have A:2<μ.colLen 0:=YoungDiagram.mem_iff_lt_colLen.mp H
  have B:1<μ.colLen 1:=YoungDiagram.mem_iff_lt_colLen.mp N
  simp only [l,YoungDiagram.get_rowLens,YoungDiagram.rowLen_transpose] at ind0 ind1
  rw [equal,List.length_cons,List.length_cons] at L
  rw [equal] at leap
  refine ⟨c,e,t,leap.symm,?_,by omega,by omega⟩
  dsimp only [k] at L;split_ifs at * <;>omega
theorem actual_prefix_break (μ:YoungDiagram) {j S:ℕ} (jp:2≤j)
    (bound:rowPrefix μ.transpose j≤S) (big:S<μ.card)
    (H:(2,0)∈μ) (N:(1,1)∈μ):
    let l:=μ.transpose.rowLens
    ∃q u,0<q ∧ j*q≤S ∧ q≤u ∧ u+(j-1)*q≤S ∧
      (∀x∈l.drop j,x≤q) ∧ (∀x∈l.take j,q≤x) ∧
      ∀a:ℕ,(a=0 ∨ 4≤j)→∃h₁ h₂ mid,
        l.take j=(h₁::h₂::mid)++(if a=0 then [] else [u,q]) ∧
        mid.length=j-2-(if a=0 then 0 else 2) ∧ 3≤h₁ ∧ 2≤h₂:=by
  obtain ⟨q,u,_,rest⟩:=actual_prefix_break_at μ jp bound big H N
  exact ⟨q,u,rest⟩
#print axioms actual_prefix_break_at
#print axioms actual_prefix_break
end
end KiwiLean.S0047.Adaptive
