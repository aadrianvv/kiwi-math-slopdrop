import KiwiLean.R398.KSHalfGraph

/-! A selected trivalent loop configuration has degree at most two
away from disorders, and degree one at the disorders. The ordered
prefix from a disorder to the first vertex of a fixed test set is
therefore recoverable after any toggle that retains its edges. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS

open Set
open scoped Classical
noncomputable section

namespace HalfGraph

variable {V E : Type*} (g : HalfGraph V E) [Fintype E]

def PreviousOK (σ : E → ZMod 2) (x : V) : Option E → Prop
  | none => g.selectedDegree σ x ≤ 1
  | some e => g.picked σ x e

theorem next_unique {σ : E → ZMod 2} {x : V} {prev : Option E}
    (deg : g.selectedDegree σ x ≤ 2) (ok : g.PreviousOK σ x prev)
    {e f : E} (he : g.picked σ x e) (hf : g.picked σ x f)
    (eFresh : some e ≠ prev) (fFresh : some f ≠ prev) : e=f := by
  by_contra diff
  have em := g.picked_iff_mem.mp he
  have fm := g.picked_iff_mem.mp hf
  cases prev with
  | none =>
    have one : (g.pickedSet σ x).card ≤ 1 := ok
    have inc : ({e,f} : Finset E) ⊆ g.pickedSet σ x := by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact em
      · exact fm
    have many := Finset.card_le_card inc
    have exactCard : ({e,f} : Finset E).card = 2 := by simp [diff]
    omega
  | some p =>
    have pe : e ≠ p := fun h => eFresh (congrArg some h)
    have pf : f ≠ p := fun h => fFresh (congrArg some h)
    have pm := g.picked_iff_mem.mp (show g.picked σ x p from ok)
    have inc : ({e,f,p} : Finset E) ⊆ g.pickedSet σ x := by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · exact em
      · exact fm
      · exact pm
    have three := Finset.card_le_card inc
    have exactCard : ({e,f,p}:Finset E).card = 3 := by simp [diff,pe,pf]
    have two : (g.pickedSet σ x).card ≤ 2 := deg
    omega

end HalfGraph

inductive FirstHit {V E : Type*} (g : HalfGraph V E) (σ : E → ZMod 2) (A : Set V) :
    Option E → V → V → List E → Prop where
  | stop {prev : Option E} {x : V} : x ∈ A → FirstHit g σ A prev x x []
  | next {prev : Option E} {x y t : V} {e : E} {es : List E} :
      x ∉ A → g.Joins e x y → σ e=1 → some e ≠ prev →
      FirstHit g σ A (some e) y t es → FirstHit g σ A prev x t (e::es)

namespace Route

variable {V E : Type*} {g : HalfGraph V E}

theorem append {x y z : V} {p q : List E} (left : Route g x y p) (right : Route g y z q) :
    Route g x z (p++q) := by
  induction left with
  | nil => exact right
  | cons h _ ih => exact Route.cons h (ih right)

theorem reverse {x y : V} {p : List E} (h : Route g x y p) : Route g y x p.reverse := by
  induction h with
  | nil x => exact Route.nil x
  | cons hh _ ih =>
    rw [List.reverse_cons]
    exact ih.append (Route.cons (g.joins_symm hh) (Route.nil _))

theorem reachable {σ : E → ZMod 2} {x y : V} {p : List E} (h : Route g x y p)
    (chosen : ∀ e ∈ p, σ e = 1) : (g.selected σ).Reachable x y := by
  induction h with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons x y z e es edge next ih =>
    have selected : (g.selected σ).Adj x y := ⟨e,edge,chosen e (List.mem_cons.mpr (Or.inl rfl))⟩
    exact selected.reachable.trans (ih (fun f hf => chosen f (List.mem_cons.mpr (Or.inr hf))))

end Route

namespace FirstHit

variable {V E : Type*} {g : HalfGraph V E} {σ : E → ZMod 2} {A : Set V}
    {prev : Option E} {x t : V} {p : List E}

theorem route (h : FirstHit g σ A prev x t p) : Route g x t p := by
  induction h with
  | stop => exact Route.nil _
  | next _ h _ _ _ ih => exact Route.cons h ih

theorem target_mem (h : FirstHit g σ A prev x t p) : t ∈ A := by
  induction h with
  | stop a => exact a
  | next _ _ _ _ _ ih => exact ih

theorem edge_picked (h : FirstHit g σ A prev x t p) : ∀ e ∈ p, σ e=1 := by
  induction h with
  | stop =>
    intro e he
    simp at he
  | @next prev x y t e es off edge on fresh rest ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact on
    · exact ih f hf

theorem reachable (h : FirstHit g σ A prev x t p) : (g.selected σ).Reachable x t :=
  h.route.reachable h.edge_picked

theorem edge_not_inside (h : FirstHit g σ A prev x t p) {e : E} (mem : e ∈ p) :
    ¬ (g.left e ∈ A ∧ g.right e ∈ A) := by
  induction h with
  | stop => simp at mem
  | @next prev x y t f es off edge on fresh rest ih =>
    rcases List.mem_cons.mp mem with rfl|hmem
    · intro yes
      rcases edge with ⟨l,r⟩|⟨l,r⟩
      · exact off (l ▸ yes.1)
      · exact off (r ▸ yes.2)
    · exact ih hmem

theorem transfer {σ' : E → ZMod 2} (h : FirstHit g σ A prev x t p)
    (keep : ∀ e ∈ p, σ' e=σ e) : FirstHit g σ' A prev x t p := by
  induction h with
  | stop h => exact .stop h
  | @next prev x y t e es off edge on fresh rest ih =>
    exact .next off edge ((keep e (List.mem_cons.mpr (Or.inl rfl))).trans on) fresh
      (ih (fun f hf => keep f (List.mem_cons.mpr (Or.inr hf))))

theorem transfer_toggle (h : FirstHit g σ A prev x t p) (q : List E)
    (keep : ∀ e ∈ p, e ∉ q) : FirstHit g (σ+routeWire q) A prev x t p := by
  apply h.transfer
  intro e he
  simp only [Pi.add_apply,routeWire_zero_of_notMem (keep e he),add_zero]

theorem unique [Fintype E] {t' : V} {p' : List E}
    (h : FirstHit g σ A prev x t p) (h' : FirstHit g σ A prev x t' p')
    (bounds : ∀ w, g.selectedDegree σ w ≤ 2) (ok : g.PreviousOK σ x prev) :
    t=t' ∧ p=p' := by
  induction h generalizing t' p' with
  | stop inside =>
    cases h' with
    | stop _ => exact ⟨rfl,rfl⟩
    | next outside _ _ _ _ => exact (outside inside).elim
  | @next prev x y t e es outside edge on fresh tail ih =>
    cases h' with
    | stop inside => exact (outside inside).elim
    | @next _ _ y' _ f fs outside' edge' on' fresh' tail' =>
      have ee : e=f := g.next_unique (bounds x) ok
        ⟨(g.joins_incident edge).1,on⟩ ⟨(g.joins_incident edge').1,on'⟩ fresh fresh'
      subst f
      have yy : y=y' := g.otherEnd_unique edge edge'
      subst y'
      obtain ⟨tt,pp⟩ := ih tail' ⟨(g.joins_incident edge).2,on⟩
      exact ⟨tt,congrArg (List.cons e) pp⟩

private theorem from_path_aux {x y : V} (p : (g.selected σ).Walk x y) (path : p.IsPath)
    (target : y ∈ A) (prev : Option E)
    (sep : ∀ e, prev=some e → ∃ w, w ∉ p.support ∧ g.Joins e x w) :
    ∃ t : V, ∃ es : List E, FirstHit g σ A prev x t es := by
  induction p generalizing prev with
  | @nil u => exact ⟨u,[],.stop target⟩
  | @cons x u y ad rest ih =>
    by_cases inA : x ∈ A
    · exact ⟨x,[],.stop inA⟩
    obtain ⟨e,edge,on⟩ := ad
    obtain ⟨isPath,off⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).mp path
    have fresh : some e ≠ prev := by
      intro q
      obtain ⟨w,hw,ew⟩ := sep e q.symm
      have eq : u=w := g.otherEnd_unique edge ew
      exact hw (eq ▸ (show u ∈ (SimpleGraph.Walk.cons (show (g.selected σ).Adj x u from ⟨e,edge,on⟩) rest).support
        from List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest)))
    have newSep (f : E) (eq : some e=some f) : ∃ w, w ∉ rest.support ∧ g.Joins f u w := by
      have eq' := Option.some.inj eq
      subst f
      exact ⟨x,off,g.joins_symm edge⟩
    obtain ⟨t,es,h⟩ := ih isPath target (some e) newSep
    exact ⟨t,e::es,.next inA edge on fresh h⟩

theorem exists_of_reaches {x y : V} (h : (g.selected σ).Reachable x y) (hit : y ∈ A) :
    ∃ t : V, ∃ es : List E, FirstHit g σ A none x t es := by
  obtain ⟨p,hp⟩ := h.exists_isPath
  exact from_path_aux p hp hit none (fun _ q => nomatch q)

end FirstHit

#print axioms FirstHit.unique
#print axioms FirstHit.transfer_toggle
#print axioms FirstHit.exists_of_reaches

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS

