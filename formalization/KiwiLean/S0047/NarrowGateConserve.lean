import KiwiLean.S0047.NarrowGateMatching

/-! Read a literal 0–1 flow from the stub matching. Vertex conservation
is an equality of finite sets related by the same bijection, not a
numerical feasibility oracle. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped Classical
variable {V E S D : Type*} [Fintype E] [Fintype S] [Fintype D]
variable [DecidableEq V]

def used (f : E⊕S ≃ E⊕D) (e : E) : Prop := f (Sum.inl e)≠Sum.inl e

/-- The selected arcs obey ordinary supply + incoming = demand + outgoing
at every vertex, including parallel arcs represented by distinct stubs. -/
theorem stubConservation (head tail : E→V) (supply : S→V) (demand : D→V)
    (f : E⊕S ≃ E⊕D) (hf : ∀ a,permitted head tail supply demand a (f a)) (v : V) :
    (Finset.univ.filter fun e : E=>used f e ∧ head e=v).card +
      (Finset.univ.filter fun s : S=>supply s=v).card =
    (Finset.univ.filter fun e : E=>used f e ∧ tail e=v).card +
      (Finset.univ.filter fun d : D=>demand d=v).card := by
  classical
  let activeL (a : E⊕S) := ∀ e : E,a=Sum.inl e→f a≠Sum.inl e
  let activeR (b : E⊕D) := ∀ e : E,b=Sum.inl e→f.symm b≠Sum.inl e
  have transfer (a : E⊕S) : activeR (f a) ↔ activeL a := by
    constructor
    · intro h e he hfe
      exact h e hfe (by simpa using he)
    · intro h e he hfe
      exact h e (by simpa using hfe) he
  have loc (a : E⊕S) (ha : activeL a) : leftLoc head supply a=rightLoc tail demand (f a) := by
    rcases hf a with h|⟨e,he,hfe⟩
    · exact h
    · exact False.elim (ha e he hfe)
  let L : Finset (E⊕S):=(Finset.univ.filter fun e : E=>used f e ∧ head e=v).disjSum
    (Finset.univ.filter fun s : S=>supply s=v)
  let R : Finset (E⊕D):=(Finset.univ.filter fun e : E=>used f e ∧ tail e=v).disjSum
    (Finset.univ.filter fun d : D=>demand d=v)
  have Lmem (a : E⊕S) : a∈L ↔ activeL a ∧ leftLoc head supply a=v := by
    cases a with
    | inl e => simp only [L,Finset.inl_mem_disjSum,Finset.mem_filter,Finset.mem_univ,true_and]; simp [activeL,leftLoc,used]
    | inr s => simp [L,activeL,leftLoc]
  have unused_equiv (e : E) : f.symm (Sum.inl e)=Sum.inl e ↔ f (Sum.inl e)=Sum.inl e := by
    constructor
    · intro h; have H:=congrArg f h;simpa using H.symm
    · intro h; have H:=congrArg f.symm h;simpa using H.symm
  have Rmem (b : E⊕D) : b∈R ↔ activeR b ∧ rightLoc tail demand b=v := by
    cases b with
    | inl e => simp only [R,Finset.inl_mem_disjSum,Finset.mem_filter,Finset.mem_univ,true_and]; simp [activeR,rightLoc,used,unused_equiv]
    | inr d => simp [R,activeR,rightLoc]
  have H : L.map f.toEmbedding=R := by
    ext b
    obtain ⟨a,rfl⟩:=f.surjective b
    rw [Rmem,Finset.mem_map_equiv,Equiv.symm_apply_apply,Lmem,transfer]
    constructor
    · rintro ⟨ha,hv⟩;exact ⟨ha,(loc a ha).symm.trans hv⟩
    · rintro ⟨ha,hv⟩;exact ⟨ha,(loc a ha).trans hv⟩
  have E := congrArg Finset.card H
  simpa only [Finset.card_map, L,R,Finset.card_disjSum] using E

#print axioms stubConservation
end
end KiwiLean.S0047.NarrowGate
