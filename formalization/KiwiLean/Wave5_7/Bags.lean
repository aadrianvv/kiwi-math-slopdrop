import KiwiLean.Wave5_7.Sparsifier

namespace KiwiLean.Wave5_7

open Relation Finset
variable {T V I E : Type*} [DecidableEq V] [DecidableEq I]

theorem path_crosses_colour (adj : T → T → Prop) (colour : T → I) {u v : T}
    (hpath : ReflTransGen adj u v) (hne : colour u ≠ colour v) :
    ∃ a b, adj a b ∧ colour a = colour u ∧ colour b ≠ colour u := by
  induction hpath with
  | refl => exact (hne rfl).elim
  | @tail x y h e ih =>
    classical
    by_cases h : colour x = colour u
    · exact ⟨x,y,e,h,Ne.symm hne⟩
    · exact ih (Ne.symm h)

def bagInter (bag : T → Finset V) (boundary : I → Finset T) (i : I) : Finset V :=
  (boundary i).biUnion bag

theorem mem_bagInter_of_colour_diff (adj : T → T → Prop) (bag : T → Finset V)
    (colour : T → I) (boundary : I → Finset T)
    (hcross : ∀ a b, adj a b → colour a ≠ colour b →
      a ∈ boundary (colour a) ∨ b ∈ boundary (colour a))
    (hpath : ∀ x {u v}, x ∈ bag u → x ∈ bag v →
      ReflTransGen (fun a b => adj a b ∧ x ∈ bag a ∧ x ∈ bag b) u v)
    {x : V} {u v : T} (hu : x ∈ bag u) (hv : x ∈ bag v) (hne : colour u ≠ colour v) :
    x ∈ bagInter bag boundary (colour u) := by
  obtain ⟨a,b,⟨hadj,ha,hb⟩,hc,hd⟩ := path_crosses_colour _ colour (hpath x hu hv) hne
  rcases hcross a b hadj (hc ▸ hd.symm) with h | h
  · exact Finset.mem_biUnion.mpr ⟨a, hc ▸ h, ha⟩
  · exact Finset.mem_biUnion.mpr ⟨b, hc ▸ h, hb⟩

omit [DecidableEq I] in
theorem bagInter_card (bag : T → Finset V) (boundary : I → Finset T)
    (i : I) (w d : ℕ) (hbag : ∀ t, (bag t).card ≤ w)
    (hboundary : (boundary i).card ≤ d) :
    (bagInter bag boundary i).card ≤ d*w := by
  exact (Finset.card_biUnion_le_card_mul _ _ _ (fun t _ => hbag t)).trans
    (Nat.mul_le_mul_right w hboundary)

def edgePart (colour : T → I) (home : E → T) (e : E) : I := colour (home e)

omit [DecidableEq V] in
theorem vertex_touches_bag (ends : E → V × V) (bag : T → Finset V)
    (colour : T → I) (home : E → T) (S : Finset E)
    (hhome : ∀ e ∈ S, (ends e).1 ∈ bag (home e) ∧ (ends e).2 ∈ bag (home e))
    {i : I} {x y : V}
    (he : subEdge ends (partEdges (edgePart colour home) S i) x y) :
    ∃ u, colour u = i ∧ x ∈ bag u ∧ y ∈ bag u := by
  obtain ⟨e,he,hxy⟩ := he
  obtain ⟨hS,hc⟩ := Finset.mem_filter.mp he
  obtain ⟨hx,hy⟩ := hhome e hS
  refine ⟨home e,hc,?_⟩
  rcases hxy with he | he
  · simpa [he] using And.intro hx hy
  · simpa [he] using And.intro hy hx

theorem bagInter_shared (adj : T → T → Prop) (ends : E → V × V)
    (bag : T → Finset V) (colour : T → I) (boundary : I → Finset T)
    (home : E → T) (S : Finset E)
    (hhome : ∀ e ∈ S, (ends e).1 ∈ bag (home e) ∧ (ends e).2 ∈ bag (home e))
    (hcross : ∀ a b, adj a b → colour a ≠ colour b →
      a ∈ boundary (colour a) ∨ b ∈ boundary (colour a))
    (hpath : ∀ x {u v}, x ∈ bag u → x ∈ bag v →
      ReflTransGen (fun a b => adj a b ∧ x ∈ bag a ∧ x ∈ bag b) u v)
    {i j : I} {x y z : V} (hne : i ≠ j)
    (hxy : subEdge ends (partEdges (edgePart colour home) S i) x y)
    (hyz : subEdge ends (partEdges (edgePart colour home) S j) y z) :
    y ∈ bagInter bag boundary i ∧ y ∈ bagInter bag boundary j := by
  obtain ⟨u,hu,_,hyu⟩ := vertex_touches_bag ends bag colour home S hhome hxy
  obtain ⟨v,hv,hyv,_⟩ := vertex_touches_bag ends bag colour home S hhome hyz
  have H : colour u ≠ colour v := by rw [hu,hv]; exact hne
  exact ⟨hu ▸ mem_bagInter_of_colour_diff adj bag colour boundary hcross hpath hyu hyv H,
    hv ▸ mem_bagInter_of_colour_diff adj bag colour boundary hcross hpath hyv hyu H.symm⟩

theorem bagInter_terminal (adj : T → T → Prop) (bag : T → Finset V)
    (colour : T → I) (boundary : I → Finset T)
    (hcross : ∀ a b, adj a b → colour a ≠ colour b →
      a ∈ boundary (colour a) ∨ b ∈ boundary (colour a))
    (hpath : ∀ x {u v}, x ∈ bag u → x ∈ bag v →
      ReflTransGen (fun a b => adj a b ∧ x ∈ bag a ∧ x ∈ bag b) u v)
    {x : V} {u v : T} (hu : x ∈ bag u) (hv : x ∈ bag v)
    (hV : v ∈ boundary (colour v)) :
    x ∈ bagInter bag boundary (colour u) := by
  by_cases h : colour u = colour v
  · exact Finset.mem_biUnion.mpr ⟨v,h.symm ▸ hV,hv⟩
  · exact mem_bagInter_of_colour_diff adj bag colour boundary hcross hpath hu hv h

#print axioms bagInter_shared
end KiwiLean.Wave5_7
