import KiwiLean.R404.FiniteBernoulliRusso

/-!
# Signed Russo formula for arbitrary finite Boolean events

For non-monotone arm events, a bit can create or destroy a witness.
Pairing the two configurations over the undifferentiated coordinates
keeps both orientations of this difference, even at p = 0 and p = 1.
-/

open Set Function
open scoped Classical BigOperators
noncomputable section

namespace KiwiLean.R404

variable {α : Type*} [Fintype α]

/-- Creating the event by setting bit i to b, independent of the old bit. -/
def creates (S : Set (α → Bool)) (i : α) (b : Bool) : Set (α → Bool) :=
  {a | update a i b ∈ S ∧ update a i (!b) ∉ S}

private theorem signed_pair (S : Set (α → Bool)) (p : ℝ) (i : α) (a : α → Bool) :
    (if a ∈ S then omitWeight p i a * bitDeriv (a i) else 0) +
      (if flipAt i a ∈ S then omitWeight p i (flipAt i a) * bitDeriv (flipAt i a i) else 0) =
    ((if a ∈ creates S i true then colorWeight p a else 0) -
      (if a ∈ creates S i false then colorWeight p a else 0)) +
    ((if flipAt i a ∈ creates S i true then colorWeight p (flipAt i a) else 0) -
      (if flipAt i a ∈ creates S i false then colorWeight p (flipAt i a) else 0)) := by
  have same (b : Bool) : flipAt i a ∈ creates S i b ↔ a ∈ creates S i b := by
    simp [creates,flipAt]
  have bit : flipAt i a i = !a i := by simp [flipAt]
  have orig : update a i (a i) = a := by simp
  have swapped : update a i (!a i) = flipAt i a := rfl
  rw [same true,same false,omitWeight_flip,colorWeight_factor p i a,
    colorWeight_factor p i (flipAt i a),omitWeight_flip,bit]
  cases h : a i
  all_goals
    rw [h] at orig swapped
    simp only [Bool.not_true,Bool.not_false] at swapped
    by_cases ha : a ∈ S <;> by_cases hb : flipAt i a ∈ S
    all_goals simp [ha,hb,creates,orig,swapped,boolWeight,bitDeriv]
    all_goals ring

theorem hasDerivAt_eventWeight_signed (S : Set (α → Bool)) (p : ℝ) :
    HasDerivAt (fun q ↦ eventWeight (colorWeight q) S)
      (∑ i, (eventWeight (colorWeight p) (creates S i true) -
        eventWeight (colorWeight p) (creates S i false))) p := by
  have deriv := HasDerivAt.fun_sum (u := (Finset.univ : Finset (α → Bool)))
    (A := fun a q ↦ if a ∈ S then colorWeight q a else 0)
    (A' := fun a ↦ if a ∈ S then (∑ i, omitWeight p i a * bitDeriv (a i)) else 0) (x := p)
    (by
      intro a _
      by_cases h : a ∈ S
      · simpa only [ite_eq_left h] using hasDerivAt_colorWeight a p
      · simpa only [ite_eq_right h] using hasDerivAt_const p (0 : ℝ))
  have split (a : α → Bool) :
      (if a ∈ S then (∑ i, omitWeight p i a * bitDeriv (a i)) else 0) =
        ∑ i, if a ∈ S then omitWeight p i a * bitDeriv (a i) else 0 := by
    by_cases h : a ∈ S <;> simp [h]
  simp_rw [split] at deriv
  rw [Finset.sum_comm] at deriv
  convert deriv using 1
  · rfl
  apply Finset.sum_congr rfl
  intro i _
  let F (a : α → Bool) := if a ∈ S then omitWeight p i a * bitDeriv (a i) else 0
  let G (a : α → Bool) := (if a ∈ creates S i true then colorWeight p a else 0) -
    (if a ∈ creates S i false then colorWeight p a else 0)
  rw [eventWeight,eventWeight,← Finset.sum_sub_distrib]
  change ∑ a, G a = ∑ a, F a
  have eF : ∑ a, F (flipAt i a) = ∑ a, F a := (flipEquiv i).sum_comp F
  have eG : ∑ a, G (flipAt i a) = ∑ a, G a := (flipEquiv i).sum_comp G
  have e := Finset.sum_congr (s₁ := (Finset.univ : Finset (α → Bool))) rfl
    (fun a _ ↦ signed_pair S p i a)
  change ∑ a, (F a + F (flipAt i a)) = ∑ a, (G a + G (flipAt i a)) at e
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,eF,eG] at e
  linarith

#print axioms hasDerivAt_eventWeight_signed

end KiwiLean.R404
