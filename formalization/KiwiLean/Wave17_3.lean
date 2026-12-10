import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Fokam Souop–Bitjoka, Conjecture 13, insertion-only clause at order five.
Graphs are subsets of all ten unordered pairs on the labelled vertex set. -/
namespace KiwiLean.Wave17_3
open Finset
abbrev V := Fin 5
abbrev Edge := {p : V × V // p.1 < p.2}
abbrev Graph := Finset Edge

def adjacent (G : Graph) (x y : V) : Prop :=
  ∃ e ∈ G, e.val = (x,y) ∨ e.val = (y,x)
instance (G : Graph) (x y : V) : Decidable (adjacent G x y) := by unfold adjacent; infer_instance

/-- Every nontrivial cut is crossed by an edge. -/
def Connected (G : Graph) := ∀ U : Finset V, U.Nonempty → U ≠ univ →
  ∃ e ∈ G, decide (e.val.1 ∈ U) ≠ decide (e.val.2 ∈ U)
instance (G : Graph) : Decidable (Connected G) := by unfold Connected; infer_instance

def degree (G : Graph) (x : V) := (univ.filter (adjacent G x)).card

/-- A labelling by the elements of an abelian group realizes the graph
as a connected Cayley graph with a symmetric connection set excluding zero. -/
def presents {W : Type} [AddCommGroup W] (H : Graph) (e : V ≃ W) (S : Finset W) :=
  0 ∉ S ∧ (∀ x, x ∈ S ↔ -x ∈ S) ∧ ∀ x y, adjacent H x y ↔ e y-e x ∈ S

def Cayley (H : Graph) := Connected H ∧ ∃ (W : Type) (alg : AddCommGroup W)
    (e : V ≃ W) (S : Finset W), @presents W alg H e S

private theorem presentation_degree {W : Type} [AddCommGroup W] {H : Graph}
    {e : V ≃ W} {S : Finset W} (h : presents H e S) (x : V) : degree H x = S.card := by
  unfold degree
  apply Finset.card_bij (fun y _ => e y-e x)
  · exact fun y hy => (h.2.2 x y).mp (mem_filter.mp hy).2
  · exact fun _ _ _ _ he => e.injective (sub_left_inj.mp he)
  · intro z hz
    refine ⟨e.symm (z+e x),mem_filter.mpr ⟨mem_univ _,(h.2.2 _ _).mpr ?_⟩,?_⟩
    · simpa using hz
    · simp

private theorem regular {H : Graph} (h : Cayley H) : ∀ x y, degree H x = degree H y := by
  obtain ⟨_,W,alg,e,S,hs⟩ := h
  exact fun x y => (presentation_degree hs x).trans (presentation_degree hs y).symm

private theorem complete_cayley : Cayley univ := by
  refine ⟨by decide +kernel, V, inferInstance, Equiv.refl _, univ.erase 0, ?_, ?_, ?_⟩
  · simp
  · decide +kernel
  · decide +kernel

def star : Graph := univ.filter fun e => e.val.1 = 0
def broom : Graph := univ.filter fun e => (e.val.1 = 0 ∧ e.val.2 ≠ 4) ∨ e.val = (3,4)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem finite_bounds :
    (∀ G : Graph, Connected G → 4 ≤ G.card) ∧
    (∀ H : Graph, (star ⊆ H ∨ broom ⊆ H) → (∀ x, degree H x = degree H 0) → H = univ) := by
  constructor
  · have small : ∀ G : Graph, G.card < 4 → ¬ Connected G := by decide +kernel
    exact fun G hc => Nat.le_of_not_gt (fun h => small G h hc)
  · decide +kernel

private theorem attainable (G : Graph) : ∃ k : ℕ, ∃ H : Graph,
    Cayley H ∧ G ⊆ H ∧ H.card - G.card = k :=
  ⟨_,univ,complete_cayley,subset_univ _,rfl⟩

noncomputable def insertions (G : Graph) : ℕ := by
  classical
  exact Nat.find (attainable G)

noncomputable def gamma (G : Graph) : ℚ := (insertions G : ℚ) / G.card

private theorem forced (G : Graph) (h : G = star ∨ G = broom) : insertions G = 6 := by
  classical
  obtain ⟨H,hH,hsub,he⟩ := Nat.find_spec (attainable G)
  have hs : star ⊆ H ∨ broom ⊆ H := h.elim (fun e => Or.inl (e ▸ hsub)) (fun e => Or.inr (e ▸ hsub))
  have hu := finite_bounds.2 H hs (fun x => regular hH x 0)
  subst H
  change Nat.find (attainable G) = 6
  rw [← he]
  rcases h with rfl | rfl <;> decide +kernel

/-- Both nonisomorphic graphs attain the maximum of the normalized insertion
cost over all connected simple graphs on five vertices. -/
theorem insertion_uniqueness_false :
    Connected star ∧ Connected broom ∧
    (¬ ∃ p : Equiv.Perm V, ∀ x y, adjacent star x y ↔ adjacent broom (p x) (p y)) ∧
    gamma star = 3/2 ∧ gamma broom = 3/2 ∧
    ∀ G : Graph, Connected G → gamma G ≤ 3/2 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_,?_,?_⟩
  · rintro ⟨p,hp⟩
    have hall (y : V) (hy : y ≠ p 0) : adjacent broom (p 0) y := by
      obtain ⟨x,rfl⟩ := p.surjective y
      have hx : x ≠ 0 := fun e => hy (congrArg p e)
      exact (hp 0 x).mp ((by decide +kernel : ∀ t : V, t ≠ 0 → adjacent star 0 t) x hx)
    exact (by decide +kernel : ∀ v : V, ¬ ∀ y : V, y ≠ v → adjacent broom v y) _ hall
  · rw [gamma, forced star (.inl rfl), show star.card = 4 by decide +kernel]
    norm_num
  · rw [gamma, forced broom (.inr rfl), show broom.card = 4 by decide +kernel]
    norm_num
  · intro G hc
    classical
    have hm := finite_bounds.1 G hc
    have hn : G.card ≤ 10 := (card_le_card (subset_univ G)).trans (by decide +kernel)
    have hi : insertions G ≤ 10-G.card := by
      apply Nat.find_min' (attainable G)
      exact ⟨univ,complete_cayley,subset_univ _,by rw [show (univ : Graph).card = 10 by decide +kernel]⟩
    have hi' : insertions G + G.card ≤ 10 := by omega
    have hh : (insertions G : ℚ) + G.card ≤ 10 := by exact_mod_cast hi'
    have hm' : (4 : ℚ) ≤ G.card := by exact_mod_cast hm
    unfold gamma
    apply (div_le_iff₀ (by positivity)).mpr
    linarith

#print axioms insertion_uniqueness_false
end KiwiLean.Wave17_3
