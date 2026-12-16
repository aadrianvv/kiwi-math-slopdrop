import KiwiLean.R412.ConeDistance

/-! R412: the exact sequence of vertices printed by the deterministic
breadth-first parent rule is the vertex sequence of a shortest walk. -/

set_option autoImplicit false
open SimpleGraph

namespace KiwiLean.R412.Stretch.Cone.Run
variable {X : Type*} [DecidableEq X] [Fintype X]

def parent (g : Adj X) (l : List X) (o x : X) : X :=
  (l.find? fun y => g x y && decide (rank g o y+1 = rank g o x)).getD x

def trace (g : Adj X) (l : List X) (o : X) : ℕ → X → X
  | 0, x => x
  | t+1, x => trace g l o t (parent g l o x)

namespace Represents
variable {g : Adj X} {G : SimpleGraph X} (H : Represents g G)
include H

theorem parent_spec {l : List X} (hl : ∀ x : X, x ∈ l) {x o : X}
    (hr : G.Reachable x o) (hne : x ≠ o) :
    G.Adj x (parent g l o x) ∧ G.Reachable (parent g l o x) o ∧
      G.dist (parent g l o x) o + 1 = G.dist x o := by
  let f (y : X) := g x y && decide (rank g o y+1 = rank g o x)
  obtain ⟨y,hy,_hyReach,hyDist⟩ := walk_parent hr hne
  have hf : f y = true := by
    simp [f,(H x y).mpr hy,H.dist_eq,hyDist]
  have hsome : l.find? f ≠ none := by
    intro hn
    exact (List.find?_eq_none.mp hn y (hl y)) hf
  cases hs : l.find? f with
  | none => exact (hsome hs).elim
  | some z =>
    have hCond := List.find?_some hs
    have hz : parent g l o x = z := by
      change (l.find? f).getD x = z
      simp [hs]
    change g x z && decide (rank g o z+1 = rank g o x) = true at hCond
    obtain ⟨hAdj,hDist⟩ := Bool.and_eq_true_iff.mp hCond
    have hG := (H x z).mp hAdj
    rw [hz]
    refine ⟨hG,hG.symm.reachable.trans hr,?_⟩
    simpa only [H.dist_eq,decide_eq_true_eq] using hDist

theorem trace_shortest {l : List X} (hl : ∀ x : X, x ∈ l) {x o : X}
    (hr : G.Reachable x o) :
    ∃ p : G.Walk x o, p.length = G.dist x o ∧
      ∀ t ≤ p.length, p.getVert t = trace g l o t x := by
  suffices S : ∀ (d : ℕ) (u : X), G.dist u o = d → G.Reachable u o →
      ∃ p : G.Walk u o, p.length = d ∧ ∀ t ≤ p.length, p.getVert t = trace g l o t u by
    exact S (G.dist x o) x rfl hr
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro u hd hreach
    by_cases h : u = o
    · subst u
      rw [dist_self] at hd
      subst d
      refine ⟨.nil,rfl,?_⟩
      intro t ht
      have hzero : t = 0 := by simpa using ht
      subst t
      rfl
    · obtain ⟨hEdge,hy,hstep⟩ := H.parent_spec hl hreach h
      let y := parent g l o u
      have hylt : G.dist y o < d := by
        change G.dist y o + 1 = G.dist u o at hstep
        omega
      obtain ⟨p,hp,hVertices⟩ := ih (G.dist y o) hylt y rfl hy
      refine ⟨p.cons hEdge,?_ ,?_⟩
      · change p.length + 1 = d
        rw [hp]
        exact hstep.trans hd
      · intro t ht
        cases t with
        | zero => rfl
        | succ k =>
          change k + 1 ≤ p.length + 1 at ht
          exact hVertices k (Nat.le_of_succ_le_succ ht)

#print axioms parent_spec
#print axioms trace_shortest
end Represents
end KiwiLean.R412.Stretch.Cone.Run
