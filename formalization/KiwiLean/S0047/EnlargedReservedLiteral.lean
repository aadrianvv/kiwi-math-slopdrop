import KiwiLean.S0047.EnlargedShortCutActual
import KiwiLean.S0047.EnlargedReservedColumns

/-! Move the literal short-column loads to the finite set of true
remaining capacities. Zero-load lead columns (including separately
reserved top capacities) are unrestricted by the dummy. -/
namespace KiwiLean.S0047.ShortTail.Greedy
noncomputable section
open OAI.Saxl Finset
open scoped BigOperators

lemma waste_zip : ∀ (xs ys : List ℕ) (t : ℕ),
    waste xs ys t = ((xs.zip ys).map (fun h => cell h.1 h.2 t)).sum
  | [],_,_ => rfl
  | _::_,[],_ => rfl
  | a::xs,b::ys,t => by simp only [waste,List.zip_cons_cons,List.map_cons,List.sum_cons,waste_zip xs ys t]

lemma waste_blank (ls xs ys : List ℕ) (t : ℕ) :
    waste (ls++xs) (List.replicate ls.length 0++ys) t = waste xs ys t :=by
  induction ls with
  | nil=>rfl
  | cons a ls ih=>simpa only [List.length_cons,List.replicate_succ,List.cons_append,waste,cell,ite_true,Nat.zero_add] using ih

def residual (ls : List (ℕ×ℕ)) (i : Fin ls.length) : ℕ := (ls.get i).1-(ls.get i).2

def occupied (ls : List (ℕ×ℕ)) : Finset (Fin ls.length) := univ.filter (fun i=>(ls.get i).2 ≠ 0)

lemma occupied_sum (xs ys : List ℕ) (t : ℕ) :
    (∑i∈occupied (xs.zip ys),(residual (xs.zip ys) i-t))=waste xs ys t :=by
  let L:=xs.zip ys
  rw [waste_zip]
  change (∑i∈occupied L,(residual L i-t))=_
  rw [occupied,sum_filter]
  let f := fun (x:ℕ×ℕ)=>cell x.1 x.2 t
  have E:(∑i:Fin L.length,f (L.get i))=(L.map f).sum:=by
    rw [←List.sum_ofFn];exact congrArg List.sum (List.ofFn_getElem_eq_map L f)
  apply Eq.trans _ E
  apply sum_congr rfl
  intro i _
  simp [f,cell,residual]

theorem reserve_true {D B:ℕ} (a: Fin D→ℕ) (lead xs ys:List ℕ)
    (dummy:∀T:Finset (Fin D),waste xs ys T.card ≤ ∑i∈Tᶜ,a i)
    (bal:let L:=(lead++xs).zip (List.replicate lead.length 0++ys); B+(∑i,a i)=∑j,residual L j)
    (realCut:let L:=(lead++xs).zip (List.replicate lead.length 0++ys);
      ∀T:Finset (Fin D),(∑i∈T,a i)≤∑j,min (residual L j) T.card) :
    let L:=(lead++xs).zip (List.replicate lead.length 0++ys)
    ∃ V:Fin L.length→Finset (Fin D),(∀i,(univ.filter (fun j=>i∈V j)).card=a i) ∧
      (∀j,(V j).card≤residual L j) ∧ (∀j∈occupied L,(V j).card=residual L j) ∧
      (∑j,(residual L j-(V j).card))=B:=by
  apply reserve_slots _ _ _ bal realCut
  intro T
  rw [occupied_sum,waste_blank]
  exact dummy T

#print axioms reserve_true
end
end KiwiLean.S0047.ShortTail.Greedy
