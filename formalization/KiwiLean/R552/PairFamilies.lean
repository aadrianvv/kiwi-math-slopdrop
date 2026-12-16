import KiwiLean.R552.LinkTransport

/-!
# Ordered pair families and finite Gibbs expectation rules

We count directed marks by their first endpoint, so that one local
exclusion estimate suffices at both ends of a symmetric family.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High
open Switch

variable {V : Type*} [DecidableEq V]

def pairs (S : Finset V) (f : V → Finset V) : Finset (V × V) :=
  S.biUnion fun a => (f a).image (Prod.mk a)

@[simp] lemma mem_pairs {S : Finset V} {f : V → Finset V} {p : V × V} :
    p ∈ pairs S f ↔ p.1 ∈ S ∧ p.2 ∈ f p.1 := by
  rcases p with ⟨a,b⟩
  simp [pairs]

lemma card_pairs (S : Finset V) (f : V → Finset V) :
    (pairs S f).card = ∑ a ∈ S, (f a).card := by
  unfold pairs
  rw [card_biUnion]
  · refine sum_congr rfl fun a _ => card_image_of_injective _ ?_
    exact fun _ _ he => (Prod.mk.inj he).2
  · intro a _ b _ hab
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,he⟩ := mem_image.mp hq
    exact hab (Prod.mk.inj he).1.symm

lemma card_pairs_real (S : Finset V) (f : V → Finset V) :
    ((pairs S f).card : ℝ) = ∑ a ∈ S, ((f a).card:ℝ) := by
  rw [card_pairs,Nat.cast_sum]

omit [DecidableEq V] in
lemma card_real_eq_sum (S : Finset V) :
    (S.card:ℝ) = ∑ _v ∈ S, (1:ℝ) := by simp

omit [DecidableEq V] in
lemma sum_le_size {T : Finset V} {f : V → ℝ} {L : ℝ} (h : ∀ a ∈ T, f a ≤ L) :
    (∑ a ∈ T, f a) ≤ (T.card:ℝ) * L :=
  (sum_le_sum h).trans_eq (by simp)

variable [Fintype V] (G : SimpleGraph V) {x : ℝ}

omit [DecidableEq V] in
lemma mean_const (hx : 0 ≤ x) (c : ℝ) : gibbsMean G x (fun _ => c) = c := by
  simpa only [gibbsMean_one G hx,mul_one] using
    mean_mul G x c (fun _ => 1)

omit [DecidableEq V] in
lemma mean_div (x : ℝ) (f : Test V) (c : ℝ) :
    gibbsMean G x (fun M => f M / c) = gibbsMean G x f / c := by
  simp only [div_eq_inv_mul,mean_mul]

lemma vacancy_nonneg (S : Finset V) (M : State V) : 0 ≤ vacancyCount S M := by
  rw [vacancy_eq_card]
  positivity

#print axioms card_pairs
#print axioms mean_const
end KiwiLean.R552.High
