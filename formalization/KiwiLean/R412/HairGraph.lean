import KiwiLean.R412.SeamSign

/-!
# R412: the augmented unweighted graph

Add one private unit-edge leaf at each chosen representative,
allowing several leaves to share their neighbor. The retraction
is nonexpanding, preserves all old distances exactly and loses
at most two on arbitrary pairs.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

variable {X Y E A U : Type*}

namespace Hair

variable (G : SimpleGraph X) (r : A → X)

def join : X ⊕ A → X ⊕ A → Prop
  | .inl x, .inl y => G.Adj x y
  | .inl x, .inr a | .inr a, .inl x => x = r a
  | .inr _, .inr _ => False

def graph : SimpleGraph (X ⊕ A) where
  Adj := join G r
  symm := ⟨by
    rintro (x|x) (y|y) h
    · exact (show G.Adj x y from h).symm
    · exact h
    · exact h
    exact h⟩
  loopless := ⟨by rintro (x|a); exact fun h => (show G.Adj x x from h).ne rfl; exact id⟩

def back : X ⊕ A → X := Sum.elim id r

theorem leaf (a : A) : (graph G r).Adj (.inl (r a)) (.inr a) := rfl

theorem old {x y : X} (h : G.Adj x y) : (graph G r).Adj (.inl x) (.inl y) := h

theorem connected (hg : G.Connected) : (graph G r).Connected := by
  obtain ⟨x⟩ := hg.nonempty
  have hw (u v : X) (p : G.Walk u v) : (graph G r).Reachable (.inl u) (.inl v) := by
    induction p with
    | nil => exact .rfl
    | cons h _ ih => exact (old G r h).reachable.trans ih
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inl x,?_⟩
  rintro (y|a)
  · exact hw _ _ (hg x y).some
  exact (hw _ _ (hg x (r a)).some).trans (leaf G r a).reachable

theorem comparison {H : SimpleGraph Y} (f : X → Y) (hg : G.Connected) (hh : H.Connected)
    (hf : ∀ x y, G.Adj x y → gd H (f x) (f y) ≤ 1) (x y : X) :
    gd H (f x) (f y) ≤ gd G x y := by
  obtain ⟨p,hp⟩ := hg.exists_walk_length_eq_dist x y
  have hu : gd H (f x) (f y) ≤ p.length := by
    clear hp
    induction p with
    | nil => simp
    | @cons a b c h w ih =>
      rw [Walk.length_cons,Nat.cast_succ]
      linarith [hf _ _ h,gd_tri hh (f a) (f b) (f c)]
  rw [hp] at hu
  exact hu

theorem retract (hg : G.Connected) (x y : X ⊕ A) :
    gd G (back r x) (back r y) ≤ gd (graph G r) x y := by
  apply comparison _ (back r) (connected G r hg) hg _ x y
  rintro (u|a) (v|b) h
  · exact (gd_adj (show G.Adj u v from h)).le
  · change u = r b at h
    simp [back,h]
  · change v = r a at h
    simp [back,h]
  exact (show False from h).elim

theorem old_dist (hg : G.Connected) (x y : X) :
    gd (graph G r) (.inl x) (.inl y) = gd G x y :=
  le_antisymm (comparison _ Sum.inl hg (connected G r hg)
    (fun _ _ h => (gd_adj (old G r h)).le) _ _) (retract G r hg (.inl x) (.inl y))

theorem to_old (x : X ⊕ A) : gd (graph G r) x (.inl (back r x)) ≤ 1 := by
  rcases x with x|a
  · change gd (graph G r) (.inl x) (.inl x) ≤ 1
    rw [gd_self]; exact zero_le_one
  exact (gd_adj (leaf G r a).symm).le

theorem via (hg : G.Connected) (x y : X ⊕ A) :
    gd (graph G r) x y ≤ gd G (back r x) (back r y) + 2 := by
  have hy := to_old G r y
  rw [gd_sym] at hy
  have hh := connected G r hg
  rw [← old_dist G r hg]
  linarith [to_old G r x,gd_tri hh x (.inl (back r x)) y,
    gd_tri hh (.inl (back r x)) (.inl (back r y)) y]

end Hair
end KiwiLean.R412.Routing
