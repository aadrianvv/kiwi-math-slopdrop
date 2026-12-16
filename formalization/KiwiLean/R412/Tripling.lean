import KiwiLean.R412.SeamTags
import Mathlib.Tactic.FinCases

/-!
# R412 §§2–3: the tripled incidence graph

The starting multigraph may have loops and parallel edges. Every
original edge gets two private degree-two clusters. Tripling makes
the directed presentation simple, so opposite endpoint tags determine
one link (including its direction). The resulting atlas is the atlas
used by the finite chart construction.
-/

set_option autoImplicit false

namespace KiwiLean.R412.Tripling

variable {X B E : Type*}

abbrev Cluster (B E : Type*) := B ⊕ (E × Bool)
abbrev Seam (E : Type*) := E × Fin 3
abbrev Dir (E : Type*) := Seam E × Bool

variable (A : Links B E)

def side : Seam E → Bool → Cluster B E
  | (e,0), false => .inl (A.src e)
  | (e,0), true => .inr (e,false)
  | (e,1), false => .inr (e,false)
  | (e,1), true => .inr (e,true)
  | (e,2), false => .inr (e,true)
  | (e,2), true => .inl (A.dst e)

def rev (l : Dir E) : Dir E := (l.1,!l.2)

def links : Links (Cluster B E) (Dir E) where
  src l := side A l.1 l.2
  dst l := side A l.1 (!l.2)

theorem no_loop (e : Seam E) (s : Bool) : side A e s ≠ side A e (!s) := by
  rcases e with ⟨i,k⟩
  fin_cases k <;> cases s <;> simp [side]

theorem simple (l m : Dir E) (hs : (links A).src l = (links A).src m)
    (ht : (links A).dst l = (links A).dst m) : l = m := by
  rcases l with ⟨⟨i,k⟩,s⟩
  rcases m with ⟨⟨j,l⟩,t⟩
  fin_cases k <;> fin_cases l <;> cases s <;> cases t <;>
    simp [links,side] at hs ht ⊢ <;> assumption

def atlas (tag : X → Cluster B E) (gate : Dir E → X)
    (hg : ∀ l, tag (gate l) = (links A).src l) :
    Atlas X (Cluster B E) (Dir E) where
  graph := links A
  tag := tag
  rev := rev
  rev_rev := by intro l; simp [rev]
  src_rev := fun _ => rfl
  simple := simple A
  gate := gate
  gate_tag := hg

def tests (mark probe : Seam E → X) : Markers.Measurements X (Seam E) (Cluster B E) where
  mark := mark
  probe := probe
  sides := side A

theorem flagged_step {G : SimpleGraph X} {D : ℝ} {x y : X}
    {mark probe : Seam E → X} {tag : X → Cluster B E}
    (ht : (tests A mark probe).Passes G D tag) (hxy : G.Adj x y)
    {e : Seam E} (he : (tests A mark probe).flag G D e x y) :
    tag x ≠ tag y ∧
    ∃! l : Dir E, (links A).src l = tag x ∧ (links A).dst l = tag y := by
  let M := tests A mark probe
  let s := M.sign G e x
  have hh : M.sign G e y = !s := by
    have hh : s ≠ M.sign G e y := he.2.2
    revert hh
    cases s <;> cases M.sign G e y <;> simp
  obtain ⟨hu,hv⟩ := (ht x y hxy).2 e he
  change tag x = side A e s at hu
  change tag y = side A e (M.sign G e y) at hv
  rw [hh] at hv
  rw [hu,hv]
  exact ⟨no_loop A e s, ⟨(e,s),⟨rfl,rfl⟩,fun l hl => simple A l (e,s) hl.1 hl.2⟩⟩

/-- An edge in the source determines a stay or a unique directed link.
The induced one-step chart is valid in the finite atlas. -/
theorem graph_step {G : SimpleGraph X} {D : ℝ} {x y : X}
    {mark probe : Seam E → X} {tag : X → Cluster B E}
    {gate : Dir E → X} (hg : ∀ l, tag (gate l) = (links A).src l)
    (ht : (tests A mark probe).Passes G D tag) (hxy : G.Adj x y) :
    (atlas A tag gate hg).path x y .stay ∨
      ∃! l, (atlas A tag gate hg).path x y (.single l) := by
  by_cases he : ∃ e, (tests A mark probe).flag G D e x y
  · obtain ⟨e,he⟩ := he
    exact .inr (flagged_step A ht hxy he).2
  exact .inl ((ht x y hxy).1 he)

end KiwiLean.R412.Tripling
