import KiwiLean.R398.KSDisorderMatching
import KiwiLean.R398.KSSwitchInjection

/-! Distinct disorder prefixes reaching the same test path are
edge-disjoint. If two such prefixes shared an edge, they would
join the two root disorders outside the test path. The path
between those disorders is already degree-saturated, which
would prevent either prefix from ever reaching the test. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS

open Set
open scoped Classical
noncomputable section

namespace HalfGraph

variable {V E : Type*} (g : HalfGraph V E)

def outsideSelected (σ : E → ZMod 2) (A : Set V) : SimpleGraph V where
  Adj x y := x∉A ∧ y∉A ∧ (g.selected σ).Adj x y
  symm := ⟨by rintro x y ⟨xo,yo,h⟩; exact ⟨yo,xo,h.symm⟩⟩
  loopless := ⟨by rintro x ⟨_,_,h⟩; exact h.ne rfl⟩

theorem outsideSelected_le (σ : E → ZMod 2) (A : Set V) :
    g.outsideSelected σ A ≤ g.selected σ :=
  fun _ _ h => h.2.2

theorem outside_support {σ : E → ZMod 2} {A : Set V} {u v : V}
    (p : (g.outsideSelected σ A).Walk u v) (off : u ∉ A) :
    ∀ x ∈ p.support, x ∉ A := by
  induction p with
  | @nil w =>
    intro x h
    have hx : x = w := by simpa using h
    exact hx.symm ▸ off
  | @cons u w v h p ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hs
    · exact off
    · exact ih h.2.1 x hs

theorem incident_at_one_endpoint {e : E} {x y z : V}
    (h : g.Joins e x y) (k : g.Incident z e) : z=x ∨ z=y := by
  rcases h with ⟨l,r⟩|⟨l,r⟩ <;> rcases k with q|q
  · exact Or.inl (q.symm.trans l)
  · exact Or.inr (q.symm.trans r)
  · exact Or.inr (q.symm.trans l)
  · exact Or.inl (q.symm.trans r)

end HalfGraph

namespace FirstHit

variable {V E : Type*} {g : HalfGraph V E} {σ : E → ZMod 2} {A : Set V}

theorem source_outside_of_mem_edge {prev : Option E} {u t : V} {p : List E}
    (h : FirstHit g σ A prev u t p) {e : E} (he : e ∈ p) : u ∉ A := by
  cases h with
  | stop _ => simp at he
  | next off _ _ _ _ => exact off

theorem reachable_outside_endpoint {prev : Option E} {u t : V} {p : List E}
    (h : FirstHit g σ A prev u t p) {e : E} (he : e ∈ p) {w : V}
    (incident : g.Incident w e) (off : w∉A) : (g.outsideSelected σ A).Reachable u w := by
  induction h with
  | stop _ => simp at he
  | @next prev u y t f fs outside join chosen fresh tail ih =>
    rcases List.mem_cons.mp he with ef|he
    · have ii : g.Incident w f := ef ▸ incident
      rcases g.incident_at_one_endpoint join ii with wu|wy
      · rw [wu]
      · rw [wy] at off ⊢
        exact (show (g.outsideSelected σ A).Adj u y from ⟨outside,off,f,join,chosen⟩).reachable
    · have yOff := tail.source_outside_of_mem_edge he
      have eout : (g.outsideSelected σ A).Adj u y := ⟨outside,yOff,f,join,chosen⟩
      exact eout.reachable.trans (ih he)

theorem disjoint_edges [Fintype E] {u v t w : V} {p q : List E}
    (huv : u≠v) (deg : ∀ s, g.selectedDegree σ s≤2)
    (du : g.selectedDegree σ u≤1) (dv : g.selectedDegree σ v≤1)
    (left : FirstHit g σ A none u t p) (right : FirstHit g σ A none v w q) :
    ∀ e ∈ p, e∉q := by
  intro e he hf
  have two := left.edge_not_inside he
  have common : ∃ s ∉ A, g.Incident s e := by
    by_cases h : g.left e ∈ A
    · exact ⟨g.right e,fun hs => two ⟨h,hs⟩,Or.inr rfl⟩
    · exact ⟨g.left e,h,Or.inl rfl⟩
  obtain ⟨s,so,si⟩ := common
  have l := left.reachable_outside_endpoint he si so
  have r := right.reachable_outside_endpoint hf si so
  obtain ⟨p,hp⟩ := (l.trans r.symm).exists_isPath
  have sat := g.selected_path_saturated (g.outsideSelected_le σ A) deg huv du dv hp
  have connected : t∈p.support :=
    HalfGraph.reachable_stays (S := {y | y∈p.support}) sat p.start_mem_support left.reachable
  exact g.outside_support p (left.source_outside_of_mem_edge he) t connected left.target_mem

end FirstHit

theorem switchData_of_three_reach {V E : Type*} [Fintype E] {g : HalfGraph V E}
    {σ : E → ZMod 2} {A : Set V} {u v c x : V}
    (uc : u≠c) (vc : v≠c) (deg : ∀ w, g.selectedDegree σ w ≤ 2)
    (du : g.selectedDegree σ u ≤ 1) (dv : g.selectedDegree σ v ≤ 1)
    (dc : g.selectedDegree σ c ≤ 1)
    (left : InterfaceHit g σ u A) (right : InterfaceHit g σ v A) (third : InterfaceHit g σ c A)
    (inside : ∀ s ∈ A, ∃ q : List E, Route g x s q ∧ ∀ e ∈ q, g.left e∈A ∧ g.right e∈A) :
    Nonempty (SwitchData g A u v c x σ) := by
  obtain ⟨a,ha,pa⟩ := left
  obtain ⟨b,hb,pb⟩ := right
  obtain ⟨d,hd,pd⟩ := third
  obtain ⟨a',le,L⟩ := FirstHit.exists_of_reaches pa ha
  obtain ⟨b',re,R⟩ := FirstHit.exists_of_reaches pb hb
  obtain ⟨d',te,T⟩ := FirstHit.exists_of_reaches pd hd
  let records : PrefixRecord V E := ⟨a',le,b',re⟩
  exact ⟨⟨records,L,R,avoidRoute_of_third_prefix L R T
    (FirstHit.disjoint_edges uc deg du dc L T) (FirstHit.disjoint_edges vc deg dv dc R T) inside⟩⟩

#print axioms FirstHit.disjoint_edges
#print axioms switchData_of_three_reach

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS

