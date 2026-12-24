import KiwiLean.S0047.NarrowNetworkCounts

/-! The exact finite capacitated transportation theorem for the colour
gate network. It is a conclusion about literal bounded integer flows;
there is no rational LP solution or integrality assumption. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped Classical BigOperators

variable {V:Type*} [Fintype V] [DecidableEq V]
def load (b:V→ℕ) (X:Finset V):ℕ:=∑i:V,if i∈X then b i else 0
def boundaryCapacity (C:V→V→ℕ) (X:Finset V):ℕ:=
  ∑i:V,∑j:V,if i∈X ∧ j∉X then C i j else 0

theorem integral_flow (C:V→V→ℕ) (b d:V→ℕ) (balance:(∑i,b i)=∑i,d i)
    (cut:∀X:Finset V,load b X ≤ load d X+boundaryCapacity C X):
    ∃f:V→V→ℕ,(∀i j,f i j≤C i j) ∧ ∀v:V,(∑i,f i v)+b v=(∑j,f v j)+d v:=by
  let head:=fun e:Arcs C=>e.2.1
  let tail:=fun e:Arcs C=>e.1
  let source:=fun s:Tickets b=>s.1
  let sink:=fun s:Tickets d=>s.1
  have bal:Fintype.card (Tickets b)=Fintype.card (Tickets d):=by simpa only [Fintype.card_sigma,Fintype.card_fin] using balance
  have cuts (X:Finset V):
    (univ.filter (fun a:(Arcs C)⊕Tickets b=> match a with
       | .inl e=>head e∈X ∧ tail e∈X | .inr s=>source s∈X)).card ≤
    (univ.filter (fun a:(Arcs C)⊕Tickets d=>rightLoc tail sink a∈X)).card:=by
    rw [count_sum,count_sum]
    have I : (univ.filter (fun x:Arcs C=>head x∈X ∧ tail x∈X)).card=
        ∑i:V,∑j:V,if j∈X ∧ i∈X then C i j else 0:=by
      convert count_arcs_full C (fun i j=>j∈X ∧ i∈X) using 1
    have O : (univ.filter (fun x:Arcs C=>tail x∈X)).card=
        ∑i:V,∑j:V,if i∈X then C i j else 0:=by
      convert count_arcs_full C (fun i _=>i∈X) using 1
    have L: (∑i:V,∑j:V,if j∈X ∧ i∈X then C i j else 0)+load b X ≤
      (∑i:V,∑j:V,if i∈X then C i j else 0)+load d X:=by
      have split:(∑i:V,∑_j:V,if i∈X then C i _j else 0)=
          (∑i:V,∑j:V,if j∈X ∧ i∈X then C i j else 0)+boundaryCapacity C X:=by
        unfold boundaryCapacity;rw [←sum_add_distrib]
        apply sum_congr rfl;intro i _;rw [←sum_add_distrib]
        apply sum_congr rfl;intro j _
        by_cases a:i∈X <;> by_cases b':j∈X <;> simp [a,b']
      rw [split];have H:=cut X;omega
    rw [←I,←O] at L
    have T:=count_tickets b (fun i=>i∈X)
    have U:=count_tickets d (fun i=>i∈X)
    change _ = load b X at T
    change _ = load d X at U
    rw [←T,←U] at L
    convert L using 1 <;> congr 2 <;> ext x <;> simp [head,tail,source]
  obtain ⟨σ,good⟩:=stubMatching head tail source sink bal (fun X=>by
    convert cuts X using 1; congr 1; ext a; cases a <;> simp)
  let f:=fun i j=>(univ.filter (fun s:Fin (C i j)=>used σ ⟨i,j,s⟩)).card
  refine ⟨f,fun i j=>?_,fun v=>?_⟩
  · have H:=card_le_card (filter_subset (fun s:Fin (C i j)=>used σ ⟨i,j,s⟩) univ)
    simpa only [card_univ,Fintype.card_fin] using H
  · have H:=stubConservation head tail source sink σ good v
    change (univ.filter (fun e:Arcs C=>used σ e ∧ e.2.1=v)).card+(univ.filter (fun s:Tickets b=>s.1=v)).card =
       (univ.filter (fun e:Arcs C=>used σ e ∧ e.1=v)).card+(univ.filter (fun s:Tickets d=>s.1=v)).card at H
    have I:=count_in C (used σ) v
    have O:=count_out C (used σ) v
    have B:=count_tickets b (fun s=>s=v)
    have D:=count_tickets d (fun s=>s=v)
    simp at B D
    calc _ = _ := congrArg₂ (·+·) I.symm B.symm
         _ = _ := by convert H using 1 <;> congr 2 <;> ext x <;> simp
         _ = _ := congrArg₂ (·+·) O D

#print axioms integral_flow
end
end KiwiLean.S0047.NarrowGate
