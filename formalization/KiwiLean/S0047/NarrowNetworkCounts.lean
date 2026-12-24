import KiwiLean.S0047.NarrowGateConserve
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Exact finite cardinalities for decoding the unit-arc realization into
integer capacities and integer flow. Parallel arcs are separately labelled. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped BigOperators Classical

variable {V : Type*} [Fintype V]
abbrev Tickets (b:V→ℕ):=Σ i:V,Fin (b i)
abbrev Arcs (c:V→V→ℕ):=Σ i:V,Σ j:V,Fin (c i j)

theorem count_sum {E S:Type*} [Fintype E] [Fintype S] (p:E⊕S→Prop) [DecidablePred p]:
    (univ.filter p).card=(univ.filter (fun x:E=>p (.inl x))).card+(univ.filter (fun y:S=>p (.inr y))).card:=by
  classical
  rw [←card_disjSum]
  congr 1;ext a;cases a <;> simp

theorem count_sigma {A:Type*} [Fintype A] {B:A→Type*} [∀i,Fintype (B i)] (p:(Σ i,B i)→Prop) [DecidablePred p]:
    (univ.filter p).card=∑i:A,(univ.filter (fun b:B i=>p ⟨i,b⟩)).card:=by
  classical
  rw [←card_sigma]
  congr 1;ext a
  rcases a with ⟨i,b⟩;simp

theorem count_tickets (b:V→ℕ) (g:V→Prop) [DecidablePred g]:
    (univ.filter (fun e:Tickets b=>g e.1)).card=∑i:V,if g i then b i else 0:=by
  rw [count_sigma];apply sum_congr rfl;intro i _
  by_cases w:g i <;> simp [w]

theorem count_arcs (c:V→V→ℕ) (p:Arcs c→Prop) (g:V→V→Prop) [DecidableRel g]:
    (univ.filter (fun e:Arcs c=>p e ∧ g e.1 e.2.1)).card=
      ∑i:V,∑j:V,if g i j then (univ.filter (fun s:Fin (c i j)=>p ⟨i,j,s⟩)).card else 0:=by
  rw [count_sigma];apply sum_congr rfl;intro i _
  rw [count_sigma];apply sum_congr rfl;intro j _
  by_cases w:g i j <;> simp [w]

theorem count_arcs_full (c:V→V→ℕ) (g:V→V→Prop) [DecidableRel g]:
    (univ.filter (fun e:Arcs c=>g e.1 e.2.1)).card=∑i:V,∑j:V,if g i j then c i j else 0:=by
  simpa only [true_and,filter_true,card_univ,Fintype.card_fin] using count_arcs c (fun _=>True) g

theorem count_out (c:V→V→ℕ) (p:Arcs c→Prop) (v:V):
    (univ.filter (fun e:Arcs c=>p e ∧ e.1=v)).card=∑j:V,(univ.filter (fun s:Fin (c v j)=>p ⟨v,j,s⟩)).card:=by
  trans ∑i:V,∑j:V,if i=v then (univ.filter (fun s:Fin (c i j)=>p ⟨i,j,s⟩)).card else 0
  · convert count_arcs c p (fun i _=>i=v) using 1
  calc
    _ = ∑i:V,if i=v then ∑j:V,(univ.filter (fun s:Fin (c i j)=>p ⟨i,j,s⟩)).card else 0 := by
      apply sum_congr rfl;intro i _;by_cases e:i=v <;> simp [e]
    _ = _ := by simp

theorem count_in (c:V→V→ℕ) (p:Arcs c→Prop) (v:V):
    (univ.filter (fun e:Arcs c=>p e ∧ e.2.1=v)).card=∑i:V,(univ.filter (fun s:Fin (c i v)=>p ⟨i,v,s⟩)).card:=by
  trans ∑i:V,∑j:V,if j=v then (univ.filter (fun s:Fin (c i j)=>p ⟨i,j,s⟩)).card else 0
  · convert count_arcs c p (fun _ j=>j=v) using 1
  simp

end
end KiwiLean.S0047.NarrowGate
