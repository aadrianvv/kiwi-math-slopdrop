import KiwiLean.R405.MaximumWeight
import Mathlib.Algebra.GCDMonoid.Finset

/-! The exact divisibility arguments in the symmetrized divided pullback of
the maximal orbifold weight. No analytic covering theorem is assumed here. -/
namespace KiwiLean.R405
open Function
noncomputable section

variable {X Y K : Type*}

def dividedWeight (π : X → Y) (b m : Y → ℕ) (x : X) : ℕ :=
  m (π x) / b (π x)

theorem divided_weight_factor (π : X → Y) {b m : Y → ℕ}
    (hbm : WeightDvd b m) (x : X) :
    b (π x) * dividedWeight π b m x = m (π x) := by
  rw [dividedWeight,mul_comm,Nat.div_mul_cancel (hbm (π x))]

/-- Pulling back and dividing the local degree preserves the exact
divisibility compatibility, not just the numerical inequality. -/
theorem divided_compatible (π : X → Y) (g : Y → Y) (G : X → X)
    (b m e : Y → ℕ) (E : X → ℕ) (hπ : ∀ x, π (G x) = g (π x))
    (hb : ∀ y, 0 < b y) (hbm : WeightDvd b m)
    (hc : Compatible g e m)
    (hdeg : ∀ x, e (π x) * b (π x) = E x * b (π (G x))) :
    Compatible G E (dividedWeight π b m) := by
  intro x
  have H := hc (π x)
  rw [← hπ x,← divided_weight_factor π hbm (G x),← divided_weight_factor π hbm x] at H
  have heq : e (π x) * (b (π x) * dividedWeight π b m x) =
      b (π (G x)) * (E x * dividedWeight π b m x) := by
    rw [← Nat.mul_assoc,hdeg x]
    ac_rfl
  rw [heq] at H
  exact Nat.dvd_of_mul_dvd_mul_left (hb _) H

variable [Fintype K]

def symmetrizedWeight (act : K → X → X) (v : X → ℕ) (x : X) : ℕ :=
  Finset.univ.lcm (fun k : K => v (act k x))

/-- The lcm over all physical deck transforms remains compatible. Surjectivity
of the conjugating permutation is essential for the backwards index change. -/
theorem symmetrized_compatible (act : K → X → X) (τ : K ≃ K)
    (G : X → X) (E v : X → ℕ)
    (hG : ∀ k x, G (act k x) = act (τ k) (G x))
    (hE : ∀ k x, E (act k x) = E x)
    (hv : Compatible G E v) :
    Compatible G E (symmetrizedWeight act v) := by
  intro x
  unfold symmetrizedWeight
  apply Finset.lcm_dvd
  intro k _
  have H := hv (act (τ.symm k) x)
  rw [hG,τ.apply_symm_apply,hE] at H
  exact H.trans (Nat.mul_dvd_mul_left _ (Finset.dvd_lcm (Finset.mem_univ (τ.symm k))))

/-- Whenever the deck group permutes its own action by right multiplication,
the orbit lcm is fixed by every action. -/
theorem symmetrized_invariant (act : K → X → X) (v : X → ℕ)
    (R : K → K ≃ K) (hact : ∀ i j x, act i (act j x) = act (R j i) x) :
    ∀ j x, symmetrizedWeight act v (act j x) = symmetrizedWeight act v x := by
  intro j x
  apply Nat.dvd_antisymm
  · unfold symmetrizedWeight
    apply Finset.lcm_dvd
    intro k _
    rw [hact]
    exact Finset.dvd_lcm (Finset.mem_univ (R j k))
  · unfold symmetrizedWeight
    apply Finset.lcm_dvd
    intro k _
    have H := Finset.dvd_lcm (s:=Finset.univ) (f:=fun i => v (act i (act j x)))
      (Finset.mem_univ ((R j).symm k))
    rwa [hact,(R j).apply_symm_apply] at H

/-- Descend a compatible symmetrized weight through the cover by multiplying
back the local degree. No arbitrary choice of inverse sheet occurs in the
compatibility conclusion. -/
theorem descended_compatible (π : X → Y) (g : Y → Y) (G : X → X)
    (b m e : Y → ℕ) (E v : X → ℕ) (hs : Surjective π)
    (hπ : ∀ x, π (G x) = g (π x))
    (hfactor : ∀ x, m (π x) = b (π x) * v x)
    (hv : Compatible G E v)
    (hdeg : ∀ x, e (π x) * b (π x) = E x * b (π (G x))) :
    Compatible g e m := by
  intro y
  obtain ⟨x,rfl⟩ := hs y
  rw [← hπ,hfactor (G x),hfactor x,← Nat.mul_assoc,hdeg]
  rw [mul_comm (E x) (b (π (G x))),Nat.mul_assoc]
  exact Nat.mul_dvd_mul_left _ (hv x)

/-- The nontrivial divided pullback of a two-equal-mark quotient is constant
on its two ramified singleton fibers. No new mark in the symmetrized support
then forces equality: every orbit value is either the common order or one. -/
theorem equal_orders_no_new_marks (act : K → X → X) (v : X → ℕ)
    (S : Set X) (r : ℕ)
    (hinside : ∀ x ∈ S, v x = r) (hout : ∀ x ∉ S, v x = 1)
    (hself : ∀ x, ∃ k, act k x = x)
    (hno : ∀ x ∉ S, symmetrizedWeight act v x = 1) :
    symmetrizedWeight act v = v := by
  funext x
  by_cases hx : x ∈ S
  · rw [hinside x hx]
    apply Nat.dvd_antisymm
    · unfold symmetrizedWeight
      apply Finset.lcm_dvd
      intro k _
      by_cases hk : act k x ∈ S
      · rw [hinside _ hk]
      · rw [hout _ hk]
        exact one_dvd _
    · obtain ⟨k,hk⟩ := hself x
      have H := Finset.dvd_lcm (s:=Finset.univ) (f:=fun i => v (act i x))
        (Finset.mem_univ k)
      rw [hk,hinside x hx] at H
      exact H
  · rw [hno x hx,hout x hx]

/-- Equality after the divided pullback and subsequent descent gives equality
of actual downstairs weights, using the genuine surjective cover. -/
theorem descended_eq_of_divided_eq (π : X → Y) (b m m' : Y → ℕ)
    (hs : Surjective π) (hbm : WeightDvd b m)
    (hfactor : ∀ x, m' (π x) = b (π x)*dividedWeight π b m x) : m' = m := by
  funext y
  obtain ⟨x,rfl⟩ := hs y
  rw [hfactor,divided_weight_factor π hbm]

#print axioms divided_compatible
#print axioms symmetrized_compatible
#print axioms symmetrized_invariant
#print axioms descended_compatible
#print axioms equal_orders_no_new_marks
#print axioms descended_eq_of_divided_eq
end
end KiwiLean.R405
