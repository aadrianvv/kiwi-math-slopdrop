import KiwiLean.S0047.EnlargedMediumReal
import KiwiLean.S0047.EnlargedMediumDummy
import KiwiLean.S0047.EnlargedHighTarget
import KiwiLean.S0047.EnlargedLowTarget

/-! Dummy and nonsmall rank cuts are imposed on the same concrete
tail, with no second set of independently chosen short loads. The
middle range uses the same true Ferrers capacities as the large case. -/
namespace KiwiLean.S0047.ShortTail.Medium
noncomputable section
open OAI.Saxl Finset Greedy
open scoped BigOperators

lemma residual_list (l xs ys:List ℕ) :
    ((l++xs).zip (List.replicate l.length 0++ys)).map (fun h=>h.1-h.2) = l++remain xs ys :=by
  induction l with
  | nil=>
    simp only [List.nil_append,List.length_nil,List.replicate_zero]
    induction xs generalizing ys with
    | nil=>cases ys <;>rfl
    | cons h xs I=>cases ys with
      | nil=>rfl
      | cons a ys=>change (h-a)::((xs.zip ys).map (fun h=>h.1-h.2))=(h-a)::remain xs ys;rw [I]
  | cons a ls I=>simp only [List.length_cons,List.replicate_succ,List.cons_append,List.zip_cons_cons,List.map_cons,Nat.sub_zero,I]

lemma residual_entries (L:List (ℕ×ℕ)) (f:ℕ→ℕ) :
    (∑j:Fin L.length,f (residual L j))=((L.map (fun h=>h.1-h.2)).map f).sum:=by
  rw [←List.sum_ofFn,List.map_map]
  apply congrArg List.sum
  exact List.ofFn_getElem_eq_map L (fun v=>f (v.1-v.2))

lemma pack_lists {D B:ℕ} (a: Fin D→ℕ) (head xs ys:List ℕ)
    (dummy:∀T:Finset (Fin D),waste xs ys T.card ≤ ∑i∈Tᶜ,a i)
    (total:B+(∑i,a i)=head.sum+(remain xs ys).sum)
    (cut:∀T:Finset (Fin D),(∑i∈T,a i)≤((head++remain xs ys).map (min T.card)).sum) :
    let L:=(head++xs).zip (List.replicate head.length 0++ys)
    ∃ V:Fin L.length→Finset (Fin D),(∀i,(univ.filter (fun j=>i∈V j)).card=a i) ∧
      (∀j,(V j).card≤residual L j) ∧ (∀j∈occupied L,(V j).card=residual L j) ∧
      (∑j,(residual L j-(V j).card))=B:=by
  let L:=(head++xs).zip (List.replicate head.length 0++ys)
  apply reserve_true a head xs ys dummy
  · have S:=residual_entries L id
    rw [show L.map (fun v=>v.1-v.2)=head++remain xs ys from residual_list ..] at S
    exact total.trans (by simpa using S.symm : head.sum+(remain xs ys).sum=∑j,residual L j)
  · change ∀T:Finset (Fin D),(∑i∈T,a i)≤∑j,min (residual L j) T.card
    intro T
    have S:=residual_entries L (min T.card)
    rw [show L.map (fun v=>v.1-v.2)=head++remain xs ys from residual_list ..] at S
    have J:(∑j,min (residual L j) T.card)=∑j,min T.card (residual L j):=by
      apply sum_congr rfl;intro j _;exact min_comm ..
    exact (cut T).trans_eq (S.symm.trans J.symm)

theorem medium_pack {m r q B h₁ h₂:ℕ} (lo:22≤m) (hi:m≤100) (R:r≤radius m)
    (hs xs:List ℕ) (six:hs.length=6) (A:q≤h₁) (C:q≤h₂) (H:∀v∈hs,q≤v)
    (qp:q≤heightBound r) (ord:xs.Pairwise (·≥·)) (cap:∀i∈xs,i≤q) (room:r+4≤(xs.map (min 4)).sum)
    (precap:((h₁-3)::(h₂-2)::hs).sum≤B+(Demand.palette m (bottom m) r).length)
    (area: boundMass m r + r≤xs.sum+r%2*q)
    (total:B+(Demand.palette m (bottom m) r).sum+r=((h₁-3)::(h₂-2)::hs).sum+xs.sum) :
    let head:=(h₁-3)::(h₂-2)::hs;let c:=Demand.palette m (bottom m) r
    ∃ ys : List ℕ, Fits ys (xs.map (min 4)) ∧ ys.sum=r ∧ (∀i∈ys,i≤4) ∧
      (r%2=1 ∨ ∀j,0<j→ys.count j%2=0) ∧
      let L:=(head++xs).zip (List.replicate head.length 0++ys)
      ∃ V:Fin L.length→Finset (Fin c.length),(∀i,(univ.filter (fun j=>i∈V j)).card=c.get i) ∧
        (∀j,(V j).card≤residual L j) ∧ (∀j∈occupied L,(V j).card=residual L j) ∧
        (∑j,(residual L j-(V j).card))=B:=by
  let c:=Demand.palette m (bottom m) r;let head:=(h₁-3)::(h₂-2)::hs
  have K:=every_parameter lo hi R
  have geom:8≤bottom m ∧ bottom m≤m-2:=by
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at K;tauto
  have R3:2*r≤3*m+4:=by unfold radius at R;split at R <;>omega
  obtain ⟨len,sz,val⟩:=Demand.real_palette (r:=r) lo geom.1 geom.2 R3
  have eq:c.length=colours m:=by dsimp [colours,c];omega
  have ds: (∑i:Fin c.length,c.get i)=c.sum:=Demand.palette_as_fin ..
  have goodColours (i:Fin c.length):(bottom m+1)/2≤c.get i ∧ c.get i≤m-2:=val _ (List.get_mem ..)
  have old :=finite_dummy_actual lo hi R qp xs ord cap room
  have resolve (d:ℕ) (e:d=colours m) (a:Fin d→ℕ) (lb:∀i,(bottom m+1)/2≤a i) :
      ∃ ys:List ℕ,Fits ys (xs.map (min 4)) ∧ ys.sum=r ∧ (∀i∈ys,i≤4) ∧
        (r%2=1 ∨ ∀j,0<j→ys.count j%2=0) ∧
        ∀T:Finset (Fin d),waste xs ys T.card≤∑i∈Tᶜ,a i:=by subst d;exact old a lb
  obtain ⟨ys,F,E,small,par,W⟩:=resolve c.length eq c.get (fun i=>(goodColours i).1)
  obtain ⟨mass,hcap⟩:=remain_data F q cap
  have tot:B+(∑i:Fin c.length,c.get i)=head.sum+(remain xs ys).sum:=by
    change B+c.sum+r=head.sum+xs.sum at total;omega
  refine ⟨ys,F,E,small,par,pack_lists c.get head xs ys W tot ?_⟩
  intro T
  have td:T.card≤c.length:=by simpa using T.card_le_univ
  by_cases z:T=∅
  · simp [z]
  have pos:0<T.card:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr z)
  by_cases isSmall:T.card≤q
  · exact (actual_demand lo hi R T).trans (actual_real_small lo hi R pos isSmall qp (by omega)
      hs (remain xs ys) six A C H hcap (by omega))
  · rw [List.map_append,List.sum_append,saturated_tail _ _ (fun x hx=>(hcap _ hx).trans (by omega))]
    change head.sum≤B+c.length at precap
    have O:c.length-T.card≤∑i∈Tᶜ,c.get i:=calc
      _ = ∑ _i∈Tᶜ,(1:ℕ):=by simp [Finset.card_compl]
      _ ≤ _:=sum_le_sum (fun i _=>by have :=(goodColours i).1;omega)
    have X:=excess_once head T.card
    have J:=split_clip head T.card
    have Y:=T.sum_add_sum_compl c.get
    omega
#print axioms medium_pack
end
end KiwiLean.S0047.ShortTail.Medium
