module

public import KiwiLean.Wave9_6MatchingComponents
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Bounded monochromatic paths and the odd core of an eligible pair. -/
@[expose] public section
namespace KiwiLean.Wave9_6

open Relation SimpleGraph
variable {V : Type*} {G : ColourGraph V} {C D : ColourComponent V}

def ColourComponent.graph (G : ColourGraph V) (C : ColourComponent V) : SimpleGraph V where
  Adj := C.rel G
  symm := ⟨fun _ _ h => ⟨C.mem_of_adj h.1 h.2,G.adj_symm h.2⟩⟩
  loopless := ⟨fun _ h => G.adj_ne h.2 rfl⟩

theorem ColourComponent.reachable (hx : x ∈ C.carrier G) (hy : y ∈ C.carrier G) :
    (C.graph G).Reachable x y := by
  rw [SimpleGraph.reachable_eq_reflTransGen]
  have reach {z : V} (h : ReflTransGen (G.adj C.c) C.root z) :
      ReflTransGen (C.graph G).Adj C.root z := by
    induction h with
    | refl => exact .refl
    | tail h e ih => exact ih.tail ⟨h,e⟩
  exact (SimpleGraph.reachable_iff_reflTransGen ..).mp
    (((SimpleGraph.reachable_iff_reflTransGen ..).mpr (reach hx)).symm.trans
      ((SimpleGraph.reachable_iff_reflTransGen ..).mpr (reach hy)))

private def parityGraph (H : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj a b := H.Adj a.1 b.1 ∧ a.2 ≠ b.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private def parityProjection (H : SimpleGraph V) : parityGraph H →g H where
  toFun := Prod.fst
  map_rel' h := h.1

private def parityFlip (H : SimpleGraph V) : parityGraph H →g parityGraph H where
  toFun a := (a.1,!a.2)
  map_rel' := by
    rintro ⟨x,a⟩ ⟨y,b⟩ ⟨h,hab⟩
    exact ⟨h,by cases a <;> cases b <;> simp_all⟩

private theorem lift_reachable {H : SimpleGraph V} {x y : V} (p : H.Walk x y) (a : Bool) :
    ∃ b, (parityGraph H).Reachable (x,a) (y,b) := by
  induction p generalizing a with
  | nil => exact ⟨a,.rfl⟩
  | cons h p ih =>
    obtain ⟨b,w⟩ := ih (!a)
    exact ⟨b, (show (parityGraph H).Adj (_,a) (_,!a) from
      ⟨h,by change a ≠ !a; cases a <;> decide⟩).reachable.trans w⟩

private theorem walk_parity {W : Type*} {H : SimpleGraph W} (f : W → Bool)
    (hf : ∀ ⦃x y⦄, H.Adj x y → f x ≠ f y) {x y : W} (p : H.Walk x y) :
    p.length % 2 = if f x = f y then 0 else 1 := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    have hne := hf h
    simp only [Walk.length_cons]
    have step (a b c : Bool) (l : ℕ) (hab : a ≠ b)
        (hl : l % 2 = if b = c then 0 else 1) :
        (l+1) % 2 = if a = c then 0 else 1 := by
      cases a <;> cases b <;> cases c <;> simp_all <;> omega
    exact step _ _ _ _ hne ih

private theorem walk_short [Fintype V] (H : SimpleGraph V) {x y : V} (h : H.Reachable x y) :
    ∃ p : H.Walk x y, p.length ≤ Fintype.card V := by
  classical
  obtain ⟨w⟩ := h
  let p := w.toPath
  refine ⟨p.val,?_⟩
  have hnodup : p.val.support.Nodup := p.property.support_nodup
  have bound := Fintype.card_le_of_injective p.val.support.get hnodup.injective_get
  rw [Fintype.card_fin, Walk.length_support] at bound
  omega

theorem ColourComponent.short_path [Fintype V] (hx : x ∈ C.carrier G) (hy : y ∈ C.carrier G) :
    ∃ p : (C.graph G).Walk x y, p.length ≤ Fintype.card V :=
  walk_short _ (C.reachable hx hy)

private theorem component_odd [Fintype V] {s : V} (hs : s ∈ C.carrier G)
    (h : ¬ Bipartite (C.rel G)) :
    ∃ p : (C.graph G).Walk s s, p.length ≤ 2 * Fintype.card V ∧ p.length % 2 = 1 := by
  classical
  let H := C.graph G
  have reach : (parityGraph H).Reachable (s,false) (s,true) := by
    by_contra hn
    have paths (x : V) (hx : x ∈ C.carrier G) :
        ∃ b, (parityGraph H).Reachable (s,false) (x,b) := by
      obtain ⟨w⟩ := C.reachable hs hx
      exact lift_reachable w false
    let f (x : V) := if hx : x ∈ C.carrier G then Classical.choose (paths x hx) else false
    have path (x : V) (hx : x ∈ C.carrier G) :
        (parityGraph H).Reachable (s,false) (x,f x) := by
      simpa only [f,dite_eq_left hx] using Classical.choose_spec (paths x hx)
    apply h
    refine ⟨f,fun {x y} he hf => hn ?_⟩
    have xy : (parityGraph H).Adj (x,f x) (y,!f y) :=
      ⟨he,by change f x ≠ !f y; rw [hf]; cases f y <;> decide⟩
    obtain ⟨q⟩ := path y (C.mem_of_adj he.1 he.2)
    exact ((path x he.1).trans xy.reachable).trans
      (show (parityGraph H).Reachable (y,!f y) (s,true) from ⟨(q.map (parityFlip H)).reverse⟩)
  obtain ⟨q,hq⟩ := walk_short _ reach
  refine ⟨q.map (parityProjection H),?_,?_⟩
  · change (q.map (parityProjection H)).length ≤ _
    rw [Walk.length_map]
    simpa [Fintype.card_prod,Nat.mul_comm] using hq
  · change (q.map (parityProjection H)).length % 2 = 1
    rw [Walk.length_map]
    simpa using walk_parity (H := parityGraph H) Prod.snd (fun {_ _} h => h.2) q

/-- The overlapping components have a bounded odd closed walk consisting of
one monochromatic segment in each component. -/
theorem eligible_odd_core [Fintype V] (h : EligiblePair G C D) :
    ∃ s t, s ∈ C.carrier G ∧ s ∈ D.carrier G ∧ t ∈ C.carrier G ∧ t ∈ D.carrier G ∧
      ∃ p : (C.graph G).Walk s t, ∃ q : (D.graph G).Walk t s,
        p.length + q.length ≤ 2 * Fintype.card V ∧ (p.length + q.length) % 2 = 1 := by
  classical
  obtain ⟨s,hsC,hsD⟩ := h.2.1
  by_cases hc : Bipartite (C.rel G)
  · by_cases hd : Bipartite (D.rel G)
    · obtain ⟨f,hf⟩ := hc
      obtain ⟨g,hg⟩ := hd
      let u (x : V) : Bool := if f s = g s then g x else !g x
      have hu {x y} (he : D.rel G x y) : u x ≠ u y := by
        dsimp [u]
        split
        · exact hg he
        · have ne := hg he
          intro hneg
          exact ne (by simpa using congrArg Bool.not hneg)
      have hs : f s = u s := by
        dsimp [u]; split <;> rename_i hh
        · exact hh
        · exact Bool.eq_not_of_ne hh
      have hn : ∃ t ∈ C.carrier G ∩ D.carrier G, f t ≠ u t := by
        by_contra! hagree
        let color (x : V) := if x ∈ C.carrier G then f x else u x
        apply h.2.2
        refine ⟨color,?_⟩
        intro x y he
        rcases he with he | he
        · simpa [color,he.1,C.mem_of_adj he.1 he.2] using hf he
        · have eq (v : V) (hv : v ∈ D.carrier G) : color v = u v := by
            by_cases hc : v ∈ C.carrier G
            · simpa [color,hc] using hagree v ⟨hc,hv⟩
            · simp [color,hc]
          rw [eq x he.1,eq y (D.mem_of_adj he.1 he.2)]
          exact hu he
      obtain ⟨t,⟨htC,htD⟩,ht⟩ := hn
      obtain ⟨p,hp⟩ := C.short_path hsC htC
      obtain ⟨q,hq⟩ := D.short_path htD hsD
      refine ⟨s,t,hsC,hsD,htC,htD,p,q,by omega,?_⟩
      have ep := walk_parity f (fun {_ _} he => hf he) p
      have eq := walk_parity u (fun {_ _} he => hu he) q
      rw [← hs] at eq
      by_cases he : f s = f t
      · rw [ite_eq_left he] at ep
        rw [ite_eq_right (by exact fun hh => ht (he.symm.trans hh.symm))] at eq
        omega
      · have he' : u t = f s := by
          cases h1 : f s <;> cases h2 : f t <;> cases h3 : u t <;> simp_all
        rw [ite_eq_right he] at ep
        rw [ite_eq_left he'] at eq
        omega
    · obtain ⟨q,hq,ho⟩ := component_odd hsD hd
      exact ⟨s,s,hsC,hsD,hsC,hsD,.nil,q,by simpa,by simpa⟩
  · obtain ⟨p,hp,ho⟩ := component_odd hsC hc
    exact ⟨s,s,hsC,hsD,hsC,hsD,p,.nil,by simpa,by simpa⟩

#print axioms eligible_odd_core

end KiwiLean.Wave9_6
