import KiwiLean.S0047.EnlargedTwistedLastNarrowCount
import KiwiLean.S0047.EnlargedTwistedLastNarrowCertificates
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl Finset
open scoped BigOperators

lemma positive_five_counts (l:List ℕ)(bounds:∀v∈l,1≤v ∧ v≤5):
    l.length=l.count 1+l.count 2+l.count 3+l.count 4+l.count 5 ∧
    l.sum=l.count 1+2*l.count 2+3*l.count 3+4*l.count 4+5*l.count 5:=by
  induction l with
  | nil=>simp
  | cons u l ih=>
    obtain ⟨hu1,hu5⟩:=bounds u (by simp)
    obtain ⟨hl,hs⟩:=ih (fun v hv=>bounds v (List.mem_cons_of_mem _ hv))
    interval_cases u <;> simp <;> omega

lemma eq_of_positive_five_counts {l k:List ℕ}
    (ls:l.Pairwise (·≥·))(ks:k.Pairwise (·≥·))
    (bounds:∀v∈l,1≤v ∧ v≤5)(bounds':∀v∈k,1≤v ∧ v≤5)
    (counts : ∀ i : ℕ, 1 ≤ i → i ≤ 5 → l.count i = k.count i):l=k:=by
  apply List.Perm.eq_of_pairwise' ls ks
  apply List.perm_iff_count.mpr
  intro i
  by_cases h : (1 ≤ i ∧ i ≤ 5)
  · exact counts i h.1 h.2
  · rw [List.count_eq_zero_of_not_mem (fun hi=>h (bounds i hi)),
        List.count_eq_zero_of_not_mem (fun hi=>h (bounds' i hi))]

lemma list_count_one_fin (l:List ℕ):
    l.count 1=(univ.filter (fun j:Fin l.length=>l.get j=1)).card:=by
  rw [Finset.card_filter,←List.sum_ofFn]
  change l.count 1=(List.ofFn ((fun v:ℕ=>if v=1 then (1:ℕ) else 0) ∘ l.get)).sum
  rw [←List.map_ofFn,List.ofFn_get]
  induction l with
  | nil=>simp
  | cons a l ih=>simp [List.count_cons,ih];split_ifs <;>omega

lemma long_plus_ones (l:List ℕ)(pos:∀v∈l,1≤v):
    l.count 1+longCount l.get=l.length:=by
  rw [list_count_one_fin]
  unfold longCount
  have e:(univ.filter (fun j:Fin l.length=>l.get j=1))=
      (univ.filter (fun j:Fin l.length=>2≤l.get j))ᶜ:=by
    ext j
    have H:=pos _ (l.get_mem j)
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl]
    omega
  rw [e,Finset.card_compl]
  have h:= (univ.filter (fun j:Fin l.length=>2≤l.get j)).card_le_univ
  simp at h ⊢
  omega

def GoodLast (r:ℕ)(xs:List ℕ):Prop :=
  (r=15→18≤xs.length+2) ∧
  (r=17→19≤xs.length+2 ∧ (xs.length+2=19→longCount xs.get≠16))

theorem classify_last_width_five {r y:ℕ}(rr:r=15∨r=16∨r=17)(xs:List ℕ)
    (sorted:(5::y::xs).Pairwise (·≥·))
    (bounds:∀v∈(5::y::xs),1≤v ∧ v≤5)
    (area:(5::y::xs).sum=55+2*r):
    GoodLast r xs ∨
      (r=15∧5::y::xs=lastRows0) ∨
      (r=17∧5::y::xs=lastRows1) ∨
      (r=17∧5::y::xs=lastRows2) ∨
      (r=17∧5::y::xs=lastRows3):=by
  let l:=5::y::xs
  have lc:l.length=xs.length+2:=by simp [l]
  obtain ⟨len,sz⟩:=positive_five_counts l bounds
  change l.sum=55+2*r at area
  have areaUpper:l.sum≤l.length*5:=sum_le_slot_bound 5 l (fun v hv=>(bounds v hv).2)
  rcases rr with rfl|rfl|rfl
  · by_cases H:18≤xs.length+2
    · exact Or.inl ⟨fun _=>H,by omega⟩
    · have C:l.count 1=0 ∧ l.count 2=0 ∧ l.count 3=0 ∧ l.count 4=0 ∧ l.count 5=17:=by omega
      refine Or.inr (Or.inl ⟨rfl,?_⟩)
      change l=lastRows0
      apply eq_of_positive_five_counts (l:=l) (k:=lastRows0) sorted (by decide) bounds (by simp [lastRows0])
      intro i lo hi;interval_cases i <;> simp [lastRows0] <;> omega
  · exact Or.inl ⟨by omega,by omega⟩
  · by_cases H:19≤xs.length+2
    · by_cases B:xs.length+2=19 ∧ longCount xs.get=16
      · have tailpos:∀v∈xs,1≤v:=fun v hv=>(bounds v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))).1
        have K:=long_plus_ones xs tailpos
        have ones:xs.count 1=1:=by omega
        have y2:2≤y:=by
          by_contra! h
          have Y:= (bounds y (by simp)).1
          have eq:y=1:=by omega
          have all:∀j:Fin xs.length,xs.get j=1:=by
            intro j
            have hi:= (List.pairwise_cons.mp sorted.of_cons).1 _ (xs.get_mem j)
            have pj:=tailpos _ (xs.get_mem j)
            omega
          have E:longCount xs.get=0:=by
            unfold longCount
            apply Finset.card_eq_zero.mpr
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro j hj
            have H:2≤xs.get j:=by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hj
            rw [all j] at H
            omega
          omega
        have c1:l.count 1=1:=by simp [l,show y≠1 by omega,ones]
        have c2:l.count 2=0:=by omega
        by_cases c3:l.count 3=0
        · have C:l.count 4=2 ∧ l.count 5=16:=by omega
          refine Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩))
          change l=lastRows1
          apply eq_of_positive_five_counts (l:=l) (k:=lastRows1) sorted (by decide) bounds (by simp [lastRows1])
          intro i lo hi;interval_cases i <;> simp [lastRows1] <;> omega
        · have C:l.count 3=1 ∧ l.count 4=0 ∧ l.count 5=17:=by omega
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩)))
          change l=lastRows2
          apply eq_of_positive_five_counts (l:=l) (k:=lastRows2) sorted (by decide) bounds (by simp [lastRows2])
          intro i lo hi;interval_cases i <;> simp [lastRows2] <;> omega
      · exact Or.inl ⟨by omega,fun _=>⟨H,fun eq ne=>B ⟨eq,ne⟩⟩⟩
    · have C:l.count 1=0 ∧ l.count 2=0 ∧ l.count 3=0 ∧ l.count 4=1 ∧ l.count 5=17:=by omega
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,?_⟩)))
      change l=lastRows3
      apply eq_of_positive_five_counts (l:=l) (k:=lastRows3) sorted (by decide) bounds (by simp [lastRows3])
      intro i lo hi;interval_cases i <;> simp [lastRows3] <;> omega

#print axioms classify_last_width_five
end
end KiwiLean.S0047.ColumnLR
