import KiwiLean.R412.Subdivision

/-!
# R412: the cut calculus for named undirected edges

Neither loops nor parallel edges are identified. Connectivity is
written as invariance of all two-colourings constant on the edge set.
The insertion alternative supplies an oriented crossing, and the
exchange implication is enough for the cycle-free greedy construction.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

namespace Diagram

variable {V E : Type*} (H : Diagram V E)

def Stable (S : Finset E) (P : V → Prop) : Prop :=
  ∀ e ∈ S, P (H.src e) ↔ P (H.dst e)

def Linked (S : Finset E) (x y : V) : Prop :=
  ∀ P : V → Prop, H.Stable S P → (P x ↔ P y)

def Forest (S : Finset E) : Prop :=
  ∀ e ∈ S, ¬H.Linked (S.erase e) (H.src e) (H.dst e)

namespace Linked

variable {H} {S T : Finset E} {x y z : V} {e : E}

@[refl] theorem refl (x : V) : H.Linked S x x := fun _ _ => Iff.rfl

@[symm] theorem symm (h : H.Linked S x y) : H.Linked S y x :=
  fun _ hp => (h _ hp).symm

@[trans] theorem trans (h : H.Linked S x y) (k : H.Linked S y z) : H.Linked S x z :=
  fun _ hp => (h _ hp).trans (k _ hp)

theorem mono (h : H.Linked S x y) (hst : S ⊆ T) : H.Linked T x y :=
  fun _ hp => h _ (fun e he => hp e (hst he))

theorem edge (he : e ∈ S) : H.Linked S (H.src e) (H.dst e) := fun _ hp => hp _ he

theorem stable (H : Diagram V E) (S : Finset E) (x : V) :
    H.Stable S (H.Linked S x) :=
  fun _ he => ⟨fun h => h.trans (edge he),fun h => h.trans (edge he).symm⟩

theorem empty (h : H.Linked ∅ x y) : x = y :=
  (h (x = ·) (by intro e he; simp at he)).mp rfl

theorem split (h : H.Linked (insert e S) x y) (hne : ¬ H.Linked S x y) :
    (H.Linked S x (H.src e) ∧ H.Linked S (H.dst e) y) ∨
    (H.Linked S x (H.dst e) ∧ H.Linked S (H.src e) y) := by
  have far {a b : V} (ha : H.Linked (insert e S) a b) (hn : ¬H.Linked S a b) :
      H.Linked S a (H.src e) ∨ H.Linked S a (H.dst e) := by
    by_contra! hh
    apply hn
    refine (ha (H.Linked S a) ?_).mp (refl _)
    intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · simp [hh.1,hh.2]
    exact stable _ _ _ _ hf
  rcases far h hne with hx|hx <;>
    rcases far h.symm (fun hy => hne hy.symm) with hy|hy
  · exact (hne (hx.trans hy.symm)).elim
  · exact .inl ⟨hx,hy.symm⟩
  · exact .inr ⟨hx,hy.symm⟩
  exact (hne (hx.trans hy.symm)).elim

theorem exchange {f : E} (h : H.Linked (insert e S) (H.src f) (H.dst f))
    (hne : ¬H.Linked S (H.src f) (H.dst f)) :
    H.Linked (insert f S) (H.src e) (H.dst e) := by
  have hf : H.Linked (insert f S) (H.src f) (H.dst f) := edge (mem_insert_self ..)
  rcases h.split hne with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ((h₁.symm.mono (subset_insert ..)).trans hf).trans (h₂.symm.mono (subset_insert ..))
  exact ((h₂.mono (subset_insert ..)).trans hf.symm).trans (h₁.mono (subset_insert ..))

end Linked

variable {H} {S : Finset E} {e : E}

theorem Forest.insert (hf : H.Forest S) (he : ¬ H.Linked S (H.src e) (H.dst e)) :
    H.Forest (insert e S) := by
  intro f h h'
  rcases mem_insert.mp h with rfl|hf'
  · rw [erase_insert_eq_erase] at h'
    exact he (h'.mono (erase_subset ..))
  have hn : f ≠ e := fun h => he (Linked.edge (h ▸ hf'))
  rw [erase_insert_of_ne hn.symm] at h'
  exact he (by simpa only [insert_erase hf'] using h'.exchange (hf f hf'))

end Diagram
end KiwiLean.R412.Routing
