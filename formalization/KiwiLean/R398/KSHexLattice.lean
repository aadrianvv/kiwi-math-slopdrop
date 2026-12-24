import KiwiLean.R398.KSHalfGraph
import KiwiLean.R404.TriangularPaths

/-! # The finite half-edge honeycomb of a triangular site domain
A vertex records one elementary triangle of site centers, and a midpoint
records one lattice side. Edges connect a triangle to its three side
midpoints. Both halves of a side are kept exactly when at least one of
its two incident hexagonal faces is in the domain. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular
open scoped BigOperators Classical
noncomputable section

def east : Site := (1,0)
def north : Site := (0,1)

abbrev Mid := Site × Fin 3
abbrev Tri := Site × Bool
abbrev RawEdge := Mid × Bool
abbrev RawVertex := Sum Tri Mid

def sideShift (i : Fin 3) : Site := ![north,east,0] i

def face₀ (m : Mid) : Site := m.1 + (![0,0,east] m.2 : Site)

def face₁ (m : Mid) : Site := m.1 + (![east,north,north] m.2 : Site)

def sideAt (t : Tri) (i : Fin 3) : Mid := (t.1 + if t.2 then sideShift i else 0,i)

def triAt (e : RawEdge) : Tri := (e.1.1 - if e.2 then sideShift e.1.2 else 0,e.2)

theorem sideAt_triAt (e : RawEdge) : sideAt (triAt e) e.1.2=e.1 := by
  apply Prod.ext
  · exact sub_add_cancel _ _
  · rfl

theorem triAt_sideAt (t : Tri) (i : Fin 3) : triAt (sideAt t i,t.2)=t := by
  apply Prod.ext
  · simp [sideAt,triAt]
  · rfl

theorem inj_tri_dir {e f : RawEdge} (t : triAt e = triAt f) (i : e.1.2=f.1.2) : e=f := by
  refine Prod.ext ?_ (congrArg (fun p : Tri => p.2) t)
  rw [← sideAt_triAt e,← sideAt_triAt f,t,i]

def Active (V : Set Site) (m : Mid) : Prop := face₀ m ∈ V ∨ face₁ m ∈ V

def fromFace (x : Site) (i : Fin 3) (right : Bool) : Mid :=
  (x - if right then (![east,north,north] i : Site) else (![0,0,east] i : Site),i)

theorem face₀_fromFace (x : Site) (i : Fin 3) : face₀ (fromFace x i false)=x := by
  simp [face₀,fromFace]

theorem face₁_fromFace (x : Site) (i : Fin 3) : face₁ (fromFace x i true)=x := by
  simp [face₁,fromFace]

theorem fromFace_face₀ (m : Mid) : fromFace (face₀ m) m.2 false=m := by
  apply Prod.ext
  · simp [face₀,fromFace]
  · rfl

theorem fromFace_face₁ (m : Mid) : fromFace (face₁ m) m.2 true=m := by
  apply Prod.ext
  · simp [face₁,fromFace]
  · rfl

theorem active_finite {V : Set Site} (h : V.Finite) : {m | Active V m}.Finite := by
  let : Fintype V := h.fintype
  let f (z : V × Fin 3 × Bool) : Mid := fromFace z.1.val z.2.1 z.2.2
  apply ((Set.toFinite (Set.univ : Set (V × Fin 3 × Bool))).image f).subset
  rintro m (l|r)
  · exact ⟨⟨⟨_,l⟩,m.2,false⟩,Set.mem_univ _,fromFace_face₀ m⟩
  · exact ⟨⟨⟨_,r⟩,m.2,true⟩,Set.mem_univ _,fromFace_face₁ m⟩

abbrev Edge (V : Set Site) := {e : RawEdge // Active V e.1}

instance {V : Set Site} [Finite V] : Finite (Edge V) := by
  let : Fintype {m // Active V m} := (active_finite (Set.toFinite V)).fintype
  apply Finite.of_injective (fun e : Edge V => ((⟨e.val.1,e.property⟩ : {m // Active V m}),e.val.2))
  intro e f z
  exact Subtype.ext (Prod.ext (congrArg (fun p => p.1.val) z) (congrArg (fun p : {m // Active V m} × Bool => p.2) z))

noncomputable instance {V : Set Site} [Finite V] : Fintype (Edge V) := Fintype.ofFinite _

def vertexSet (V : Set Site) : Set RawVertex :=
  Set.range (fun e : Edge V => Sum.inl (triAt e.val)) ∪
    Set.range (fun e : Edge V => Sum.inr e.val.1)

abbrev Vertex (V : Set Site) := ↥(vertexSet V)

instance {V : Set Site} [Finite V] : Finite (Vertex V) :=
  ((Set.finite_range _).union (Set.finite_range _)).to_subtype

noncomputable instance {V : Set Site} [Finite V] : Fintype (Vertex V) := Fintype.ofFinite _

def left {V : Set Site} (e : Edge V) : Vertex V :=
  ⟨Sum.inl (triAt e.val),Or.inl ⟨e,rfl⟩⟩

def right {V : Set Site} (e : Edge V) : Vertex V :=
  ⟨Sum.inr e.val.1,Or.inr ⟨e,rfl⟩⟩

def graph (V : Set Site) : HalfGraph (Vertex V) (Edge V) where
  left := left
  right := right
  proper := fun e same => by
    have v := congrArg (fun x : Vertex V => x.val) same
    change Sum.inl (triAt e.val) = Sum.inr e.val.1 at v
    cases v

def half {V : Set Site} {m : Mid} (h : Active V m) (b : Bool) : Edge V :=
  ⟨(m,b),h⟩

def middleVertex {V : Set Site} {m : Mid} (h : Active V m) : Vertex V :=
  right (half h false)

theorem right_half {V : Set Site} {m : Mid} (h : Active V m) (b : Bool) :
    right (half h b) = middleVertex h := Subtype.ext rfl

theorem incident_at_tri {V : Set Site} {t : Tri} {x : Vertex V} (hx : x.val=Sum.inl t)
    {e : Edge V} : (graph V).Incident x e ↔ triAt e.val=t := by
  unfold HalfGraph.Incident
  have notR : (graph V).right e≠x := by
    intro eq
    have v := congrArg Subtype.val eq
    rw [hx] at v
    change Sum.inr e.val.1 = Sum.inl t at v
    cases v
  constructor
  · intro h
    have v := congrArg Subtype.val (h.resolve_right notR)
    rw [hx] at v
    change Sum.inl (triAt e.val) = Sum.inl t at v
    exact Sum.inl.inj v
  · intro h
    apply Or.inl
    apply Subtype.ext
    rw [hx]
    exact congrArg Sum.inl h

theorem incident_at_mid {V : Set Site} {m : Mid} {x : Vertex V} (hx : x.val=Sum.inr m)
    {e : Edge V} : (graph V).Incident x e ↔ e.val.1=m := by
  unfold HalfGraph.Incident
  have notL : (graph V).left e≠x := by
    intro eq
    have v := congrArg Subtype.val eq
    rw [hx] at v
    change Sum.inl (triAt e.val) = Sum.inr m at v
    cases v
  constructor
  · intro h
    have v := congrArg Subtype.val (h.resolve_left notL)
    rw [hx] at v
    change Sum.inr e.val.1 = Sum.inr m at v
    exact Sum.inr.inj v
  · intro h
    apply Or.inr
    apply Subtype.ext
    rw [hx]
    exact congrArg Sum.inr h

theorem mid_hostDegree_le_two {V : Set Site} [Finite V] {m : Mid} {x : Vertex V}
    (hx : x.val=Sum.inr m) : (graph V).hostDegree x ≤ 2 := by
  unfold HalfGraph.hostDegree
  calc
    _ ≤ (Finset.univ : Finset Bool).card := by
      apply Finset.card_le_card_of_injOn (fun e : Edge V => e.val.2)
      · intro _ _;exact Finset.mem_univ _
      · intro e he f hf eq
        exact Subtype.ext (Prod.ext (((incident_at_mid hx).mp (Finset.mem_filter.mp he).2).trans
          ((incident_at_mid hx).mp (Finset.mem_filter.mp hf).2).symm) eq)
    _ = _ := rfl

theorem host_trivalent {V : Set Site} [Finite V] (x : Vertex V) : (graph V).hostDegree x ≤ 3 := by
  cases hx : x.val with
  | inr m => exact (mid_hostDegree_le_two hx).trans (by decide)
  | inl t =>
    unfold HalfGraph.hostDegree
    calc
      _ ≤ (Finset.univ : Finset (Fin 3)).card := by
        apply Finset.card_le_card_of_injOn (fun e : Edge V => e.val.1.2)
        · intro _ _;exact Finset.mem_univ _
        · intro e he f hf eq
          exact Subtype.ext (inj_tri_dir (((incident_at_tri hx).mp (Finset.mem_filter.mp he).2).trans
            ((incident_at_tri hx).mp (Finset.mem_filter.mp hf).2).symm) eq)
      _ = _ := rfl

theorem mid_boundary {V : Set Site} [Finite V] {m : Mid} (h : Active V m)
    (σ : Edge V → ZMod 2) :
    (graph V).boundary σ (middleVertex h) = σ (half h false)+σ (half h true) := by
  unfold HalfGraph.boundary
  have eq (e : Edge V) : (graph V).Incident (middleVertex h) e ↔
      e=half h false ∨ e=half h true := by
    rw [incident_at_mid (show (middleVertex h).val=Sum.inr m from rfl)]
    constructor
    · intro he
      cases hb : e.val.2 with
      | false => exact Or.inl (Subtype.ext (Prod.ext he hb))
      | true => exact Or.inr (Subtype.ext (Prod.ext he hb))
    · rintro (rfl|rfl) <;> rfl
  have ne : half h false≠half h true := by
    intro q
    exact Bool.false_ne_true (congrArg (fun e : Edge V => e.val.2) q)
  have summand (e : Edge V) : (if (graph V).Incident (middleVertex h) e then σ e else 0) =
      (if e=half h false then σ e else 0)+(if e=half h true then σ e else 0) := by
    rw [eq]
    by_cases h₀ : e=half h false
    · simp [h₀,ne]
    by_cases h₁ : e=half h true
    · simp [h₁,ne.symm]
    · simp [h₀,h₁]
  simp [summand, Finset.sum_add_distrib]

#print axioms host_trivalent
#print axioms mid_boundary

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
