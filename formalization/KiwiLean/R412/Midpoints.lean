import KiwiLean.R412.StretchList

/-!
# R412, LINE-POWER §1: suppressing length-two replacement paths

Parallel copies have different fresh middle vertices. Even in a
subgraph, a walk between original vertices can be projected by reading
two steps at a time, dropping detours returning to the same vertex.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Stretch
open SimpleGraph

variable {X K : Type*}

structure Midpoints (X K : Type*) where
  left : K → X
  right : K → X
  ne : ∀ k, left k ≠ right k

def suppress (Q : SimpleGraph (X ⊕ K)) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ k, Q.Adj (.inl x) (.inr k) ∧ Q.Adj (.inl y) (.inr k)
  symm := ⟨by
    rintro x y ⟨hne,k,hx,hy⟩
    exact ⟨hne.symm,k,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem lift_reachable {V Y : Type*} {G : SimpleGraph V} {H : SimpleGraph Y}
    (f : V → Y) (step : ∀ x y, G.Adj x y → H.Reachable (f x) (f y))
    {x y : V} (h : G.Reachable x y) : H.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | cons h _ ih => exact (step _ _ h).trans ih

namespace Midpoints

variable (M : Midpoints X K)

def incident : X ⊕ K → X ⊕ K → Prop
  | .inl x, .inr k | .inr k, .inl x => x = M.left k ∨ x = M.right k
  | _, _ => False

def graph : SimpleGraph (X ⊕ K) where
  Adj := M.incident
  symm := ⟨by intro u v; cases u <;> cases v <;> simp [incident]⟩
  loopless := ⟨by intro u; cases u <;> simp [incident]⟩

theorem left_adj (k : K) : M.graph.Adj (.inl (M.left k)) (.inr k) := .inl rfl

theorem right_adj (k : K) : M.graph.Adj (.inl (M.right k)) (.inr k) := .inr rfl

theorem connected {G : SimpleGraph X} (hg : G.Connected)
    (hc : ∀ x y, G.Adj x y → ∃ k, s(M.left k,M.right k) = s(x,y)) :
    M.graph.Connected := by
  obtain ⟨a⟩ := hg.nonempty
  have hh (x y : X) (h : G.Adj x y) : M.graph.Reachable (.inl x) (.inl y) := by
    obtain ⟨k,hk⟩ := hc x y h
    have hu := (M.left_adj k).reachable.trans (M.right_adj k).reachable.symm
    rcases Sym2.eq_iff.mp hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hu
    exact hu.symm
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inl a,?_⟩
  rintro (x|k)
  · exact lift_reachable Sum.inl hh (hg a x)
  exact (lift_reachable Sum.inl hh (hg a (M.left k))).trans (M.left_adj k).reachable

variable {Q : SimpleGraph (X ⊕ K)} {x y : X}

theorem mid_edge (hQ : Q ≤ M.graph) {k : K} (hne : x ≠ y)
    (hx : Q.Adj (.inl x) (.inr k)) (hy : Q.Adj (.inl y) (.inr k)) :
    s(x,y) = s(M.left k,M.right k) := by
  apply Sym2.eq_iff.mpr
  have hx' : x = M.left k ∨ x = M.right k := hQ hx
  have hy' : y = M.left k ∨ y = M.right k := hQ hy
  rcases hx' with hu|hu <;> rcases hy' with hv|hv
  · exact (hne (hu.trans hv.symm)).elim
  · exact .inl ⟨hu,hv⟩
  · exact .inr ⟨hu,hv⟩
  · exact (hne (hu.trans hv.symm)).elim

theorem sub (hQ : Q ≤ M.graph) {G : SimpleGraph X}
    (h : ∀ k, G.Adj (M.left k) (M.right k)) : suppress Q ≤ G := by
  rintro x y ⟨hne,k,hx,hy⟩
  apply (G.mem_edgeSet).mp
  rw [M.mid_edge hQ hne hx hy]
  exact (G.mem_edgeSet).mpr (h k)

theorem shrink (hQ : Q ≤ M.graph) (p : Q.Walk (.inl x) (.inl y)) :
    ∃ w : (suppress Q).Walk x y, 2*w.length ≤ p.length := by
  suffices hh : ∀ n : ℕ, ∀ {x y : X} (q : Q.Walk (.inl x) (.inl y)), q.length ≤ n →
      ∃ w : (suppress Q).Walk x y, 2*w.length ≤ q.length from hh p.length p le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
   intro x y p hp
   cases p with
   | nil => exact ⟨.nil,by simp⟩
   | @cons _ m _ h q =>
    cases m with
    | inl z => exact False.elim (hQ h)
    | inr k =>
      cases q with
      | @cons _ v _ h' r =>
        cases v with
        | inr z => exact False.elim (hQ h')
        | inl u =>
          simp only [Walk.length_cons] at hp
          obtain ⟨w,hw⟩ := ih r.length (by omega) r le_rfl
          by_cases he : x = u
          · subst u
            exact ⟨w,by simp only [Walk.length_cons]; omega⟩
          have hstep : (suppress Q).Adj x u := ⟨he,k,h,h'.symm⟩
          refine ⟨.cons hstep w,?_⟩
          simp only [Walk.length_cons]
          omega

theorem suppress_connected [Nonempty X] (hQ : Q ≤ M.graph) (h : Q.Connected) :
    (suppress Q).Connected := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨p⟩ := h (.inl x) (.inl y)
  obtain ⟨w,_⟩ := M.shrink hQ p
  exact ⟨w⟩

theorem distance (hQ : Q ≤ M.graph) (h : Q.Connected) (x y : X) :
    2*(suppress Q).dist x y ≤ Q.dist (.inl x) (.inl y) := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist (.inl x) (.inl y)
  obtain ⟨w,hw⟩ := M.shrink hQ p
  exact (Nat.mul_le_mul_left 2 (dist_le w)).trans (hw.trans hp.le)

end Midpoints
end KiwiLean.R412.Stretch
