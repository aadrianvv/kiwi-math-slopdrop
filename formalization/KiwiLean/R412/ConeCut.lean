import KiwiLean.R412.ConeDistance
import KiwiLean.R412.AverageCone

/-!
# R412: the executable sparse-layer selection

The edge table may contain repeated entries. Repetitions are charged
as separate incidences throughout, so bounded integer demands can be
handled without actually subdividing the input graph.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
namespace KiwiLean.R412.Stretch.Cone.Run

variable {X J : Type*} [dx : DecidableEq X] (g : Adj X)
    [Fintype J] (src dst : J → X)

def cheap (U A : Finset X) (d : ℕ) :=
  let b := ∑ j, if src j ∈ U ∧ dst j ∈ U ∧
    ((src j ∈ A ∧ dst j ∉ A) ∨ (src j ∉ A ∧ dst j ∈ A)) then 1 else 0
  let v := ∑ j, ((if src j ∈ A then 1 else 0) + (if dst j ∈ A then 1 else 0))
  decide (d*b ≤ v)

def sparse (U : Finset X) (k d : ℕ) (W : ℕ → Finset X) :=
  least ((range (k*d)).filter fun i => cheap src dst U (W i) d = true)

variable {G : SimpleGraph X} {o z : X} {S U : Finset X} {R k d t : ℕ} (E : Edges G J)

lemma cheap_iff (U A : Finset X) (d : ℕ) :
    cheap E.src E.dst U A d = true ↔ d*boundary E U A ≤ volume E A := by
  cases Subsingleton.elim (fun a b : X => Classical.propDecidable (a = b)) dx
  have hb : (∑ j, if E.src j ∈ U ∧ E.dst j ∈ U ∧
      ((E.src j ∈ A ∧ E.dst j ∉ A) ∨ (E.src j ∉ A ∧ E.dst j ∈ A)) then 1 else 0) =
      boundary E U A := by
    refine sum_congr rfl (fun j _ => ?_)
    by_cases h : cut U A (E.src j) (E.dst j)
    · rw [ite_eq_left h]
      unfold cut at h
      rw [ite_eq_left h]
    rw [ite_eq_right h]
    unfold cut at h
    rw [ite_eq_right h]
  simp only [cheap,decide_eq_true_eq,hb,volume,inc]

theorem sparse_ok {W : ℕ → Finset X}
    (h : ∃ i < k*d, d*boundary E U (W i) ≤ volume E (W i)) :
    let i := sparse E.src E.dst U k d W
    i < k*d ∧ d*boundary E U (W i) ≤ volume E (W i) := by
  let F := (range (k*d)).filter fun i => cheap E.src E.dst U (W i) d = true
  obtain ⟨i,hi,he⟩ := h
  have hn : F.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,(cheap_iff E ..).mpr he⟩⟩
  have hm : least F ∈ F := by rw [least,dite_eq_left hn]; exact min'_mem _ _
  obtain ⟨hl,hh⟩ := mem_filter.mp hm
  exact ⟨mem_range.mp hl,(cheap_iff E ..).mp hh⟩

def central (S : Finset X) (r : X → ℕ) (t : ℕ) := S.filter fun x => r x ≤ t

omit [DecidableEq X] [Fintype J] in
lemma central_eq (L : Layer G S o R) : central S L.rank = L.core := rfl

variable [Fintype X]

def cone (U : Finset X) (z : X) (r : X → ℕ) (i : ℕ) :=
  let a := restrict g U
  let B := ball a z (Fintype.card X)
  U.filter fun x => x ∈ B ∧ rank a z x + r z ≤ r x+2*i

variable {g}

omit [Fintype J] in
theorem cone_eq (H : Represents g G) (L : Layer G S o R) (U : Finset X) (z : X) :
    cone g U z L.rank = L.wedge U z := by
  funext i
  ext x
  simp only [cone,mem_filter,(H.portion_ok U).full,(H.portion_ok U).dist_eq,L.mem_wedge]

#print axioms sparse_ok
#print axioms cone_eq
end KiwiLean.R412.Stretch.Cone.Run
