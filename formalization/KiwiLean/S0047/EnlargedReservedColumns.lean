import KiwiLean.S0047.NarrowGatedColumns

/-! The disjoint-column requirement of §5 of the all-index staircase
proof. A short packet and the bottom staircase may not use the same
residual column. The two extremal cut tests suffice even for *part* of
the dummy reserve; leftover cells occur only outside the short packet. -/
namespace KiwiLean.S0047.ShortTail
noncomputable section
open Finset
open scoped BigOperators

theorem reserve_slots {D B:ℕ} {J:Type*} [Fintype J] [DecidableEq J] (z:J→ℕ) (Q:Finset J)
    (a:Fin D→ℕ) (bal:B+(∑i,a i)=∑j,z j)
    (realCut:∀T:Finset (Fin D),(∑i∈T,a i)≤∑j,min (z j) T.card)
    (shortGap:∀T:Finset (Fin D),(∑j∈Q,(z j-T.card))≤∑i∈Tᶜ,a i) :
    ∃V:J→Finset (Fin D),(∀i,(univ.filter (fun j=>i∈V j)).card=a i) ∧
      (∀j,(V j).card≤z j) ∧ (∀j∈Q,(V j).card=z j) ∧ (∑j:J,(z j-(V j).card))=B:=by
  classical
  let G:J→ℕ:=fun j=>if j∈Q then 0 else B
  have bal':(∑_:Fin B,(1:ℕ))+(∑i,a i)=∑j,z j:=by simpa using bal
  have rank (P:Finset (Fin B)) (T:Finset (Fin D)) :
      (∑_i∈P,(1:ℕ))+(∑i∈T,a i)≤∑j,min (z j) (min (G j) P.card+T.card):=by
    rw [show (∑_i∈P,(1:ℕ))=P.card by simp]
    have pb:P.card≤B:=by simpa using P.card_le_univ
    let C:=fun j=>min (z j) (min (G j) P.card+T.card)
    change P.card+(∑i∈T,a i)≤∑j,C j
    by_cases deep:∃j,j∉Q ∧ P.card+T.card≤z j
    · obtain ⟨j,hq,hw⟩:=deep
      have each (i:J):min (z i) T.card+(if i=j then P.card else 0)≤C i:=by
        by_cases ij:i=j
        · subst i;simp [C,G,hq,min_eq_right pb];omega
        · simp only [ite_eq_right ij,Nat.add_zero,C];omega
      have E:=Finset.sum_le_sum (s:=univ) (fun i _=>each i)
      rw [sum_add_distrib] at E
      simp only [sum_ite_eq',mem_univ,ite_true] at E
      have H:=realCut T;omega
    · have off (j:J) (hj:j∉Q):z j≤P.card+T.card:=by
        by_contra! h;exact deep ⟨j,hj,h.le⟩
      have each (j:J):C j+(if j∈Q then z j-T.card else 0)=z j:=by
        by_cases h:j∈Q
        · simp only [C,G,ite_eq_left h,Nat.zero_min,Nat.zero_add];omega
        · simp only [C,G,ite_eq_right h,Nat.add_zero,min_eq_right pb,min_eq_left (off j h)]
      have E:=Finset.sum_congr (s₁:=univ) rfl (fun i _=>each i)
      rw [sum_add_distrib,←sum_filter] at E
      simp only [filter_mem_eq_inter,univ_inter] at E
      have sc:=shortGap T
      have all:=T.sum_add_sum_compl a
      have L:(P.card+(∑i∈T,a i))+(∑j∈Q,(z j-T.card))≤(∑j,C j)+(∑j∈Q,(z j-T.card)):=calc
        _ = P.card+((∑i∈T,a i)+(∑j∈Q,(z j-T.card))) := Nat.add_assoc .. 
        _ ≤ B+((∑i∈T,a i)+(∑i∈Tᶜ,a i)) := Nat.add_le_add pb (Nat.add_le_add_left sc _)
        _ = _ := by rw [all];exact bal.trans E.symm
      exact Nat.le_of_add_le_add_right L
  obtain ⟨U,V,rows,cols,bound,load⟩:=
    NarrowGate.fill_gates (fun _:Fin B=>(1:ℕ)) a z G bal' rank
  have vcap (j:J):(V j).card≤z j:=by have:=load j;omega
  have qfull (j:J) (h:j∈Q):(V j).card=z j:=by
    have H:(U j).card=0:=Nat.eq_zero_of_le_zero (by simpa only [G,ite_eq_left h] using bound j)
    simpa only [H,Nat.zero_add] using load j
  have inc:(∑j,(V j).card)=∑i,a i:=by
    simp_rw [←cols,card_filter]
    rw [sum_comm]
    apply sum_congr rfl;intro j _
    rw [←card_filter];simp
  refine ⟨V,cols,vcap,qfull,?_⟩
  have E:(∑j:J,(z j-(V j).card))+(∑j,(V j).card)=∑j,z j:=by
    rw [←sum_add_distrib];apply sum_congr rfl;intro j _;exact Nat.sub_add_cancel (vcap j)
  omega

#print axioms reserve_slots
end
end KiwiLean.S0047.ShortTail
