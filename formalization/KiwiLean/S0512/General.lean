module

public import KiwiLean.S0512.Dual
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0512.General

open scoped BigOperators

noncomputable section

variable {Ω : Type*} [Fintype Ω]

def outcome (b : Bool) : ℝ := if b then 1 else 0

def expectation (mass : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω, f ω * mass ω

def fiberMass (mass : Ω → ℝ) (X : Ω → ℝ) (x : ℝ) : ℝ :=
  ∑ ω ∈ Finset.univ with X ω = x, mass ω

def fiberOutcome (mass : Ω → ℝ) (B : Ω → Bool) (X : Ω → ℝ) (x : ℝ) : ℝ :=
  ∑ ω ∈ Finset.univ with X ω = x, outcome (B ω) * mass ω

def PointCalibrated (mass : Ω → ℝ) (B : Ω → Bool) (X : Ω → ℝ) : Prop :=
  ∀ x, fiberOutcome mass B X x = x * fiberMass mass X x

def prior (mass : Ω → ℝ) (B : Ω → Bool) : ℝ :=
  expectation mass (fun ω ↦ outcome (B ω))

def correction (mass : Ω → ℝ) (B : Ω → Bool) (X : Ω → ℝ) (f : ℝ → ℝ) : ℝ :=
  expectation mass (fun ω ↦ (outcome (B ω) - X ω) * f (X ω))

def disagreement (mass : Ω → ℝ) (X Y : Ω → ℝ) (d : ℝ) : ℝ :=
  expectation mass (fun ω ↦ if d ≤ |X ω - Y ω| then 1 else 0)

lemma pointCalibrated_of_product {mass : Ω → ℝ} {B : Ω → Bool} {X : Ω → ℝ}
    (h : ∀ x, (∑ ω, if X ω = x then outcome (B ω) * mass ω else 0) =
      x * ∑ ω, if X ω = x then mass ω else 0) :
    PointCalibrated mass B X := by
  classical
  intro x
  simpa [fiberOutcome, fiberMass, Finset.sum_filter] using h x

lemma correction_eq_zero {mass : Ω → ℝ} {B : Ω → Bool} {X : Ω → ℝ}
    (hcal : PointCalibrated mass B X) (f : ℝ → ℝ) : correction mass B X f = 0 := by
  classical
  let t : Finset ℝ := Finset.image X Finset.univ
  have hmaps : ∀ ω ∈ (Finset.univ : Finset Ω), X ω ∈ t := by
    intro ω _
    exact Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, rfl⟩
  unfold correction expectation
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun ω ↦ (outcome (B ω) - X ω) * f (X ω) * mass ω)]
  apply Finset.sum_eq_zero
  intro x _
  have hfiber :
      (∑ ω ∈ Finset.univ with X ω = x,
        (outcome (B ω) - X ω) * f (X ω) * mass ω) =
      f x * (fiberOutcome mass B X x - x * fiberMass mass X x) := by
    calc
      _ = ∑ ω ∈ Finset.univ with X ω = x,
          f x * (outcome (B ω) * mass ω - x * mass ω) := by
        apply Finset.sum_congr rfl
        intro ω hω
        have hXx : X ω = x := (Finset.mem_filter.mp hω).2
        rw [hXx]
        ring
      _ = f x * (fiberOutcome mass B X x - x * fiberMass mass X x) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
  rw [hfiber, hcal x, sub_self, mul_zero]

lemma expectation_mono {mass f g : Ω → ℝ} (hmass : ∀ ω, 0 ≤ mass ω)
    (h : ∀ ω, f ω ≤ g ω) : expectation mass f ≤ expectation mass g := by
  unfold expectation
  exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_right (h ω) (hmass ω)

lemma expectation_add (mass f g : Ω → ℝ) :
    expectation mass (fun ω ↦ f ω + g ω) = expectation mass f + expectation mass g := by
  unfold expectation
  simp_rw [add_mul]
  exact Finset.sum_add_distrib

lemma expectation_sub (mass f g : Ω → ℝ) :
    expectation mass (fun ω ↦ f ω - g ω) = expectation mass f - expectation mass g := by
  unfold expectation
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]

lemma expectation_const_mul (mass : Ω → ℝ) (f : Ω → ℝ) (a : ℝ) :
    expectation mass (fun ω ↦ a * f ω) = a * expectation mass f := by
  unfold expectation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

lemma expectation_one_sub (mass : Ω → ℝ) (B : Ω → Bool) :
    expectation mass (fun ω ↦ 1 - outcome (B ω)) =
      expectation mass (fun _ ↦ 1) - prior mass B := by
  rw [expectation_sub]
  rfl

lemma expectation_dual_expand (mass : Ω → ℝ) (B : Ω → Bool) (X Y : Ω → ℝ)
    (f g : ℝ → ℝ) (a c : ℝ) :
    expectation mass (fun ω ↦ a * outcome (B ω) + c * (1 - outcome (B ω)) +
      (outcome (B ω) - X ω) * f (X ω) + (outcome (B ω) - Y ω) * g (Y ω)) =
    a * prior mass B + c * (expectation mass (fun _ ↦ 1) - prior mass B) +
      correction mass B X f + correction mass B Y g := by
  simp only [expectation_add, expectation_const_mul, expectation_one_sub, prior, correction]

lemma expectation_dual_bound {mass : Ω → ℝ} {B : Ω → Bool} {X Y : Ω → ℝ}
    {f g : ℝ → ℝ} {a c d : ℝ} (hmass : ∀ ω, 0 ≤ mass ω)
    (hmass1 : expectation mass (fun _ ↦ 1) = 1)
    (hX : PointCalibrated mass B X) (hY : PointCalibrated mass B Y)
    (hpoint : ∀ ω, (if d ≤ |X ω - Y ω| then 1 else 0) ≤
      a * outcome (B ω) + c * (1 - outcome (B ω)) +
        (outcome (B ω) - X ω) * f (X ω) + (outcome (B ω) - Y ω) * g (Y ω)) :
    disagreement mass X Y d ≤ a * prior mass B + c * (1 - prior mass B) := by
  calc
    disagreement mass X Y d ≤ expectation mass (fun ω ↦
        a * outcome (B ω) + c * (1 - outcome (B ω)) +
          (outcome (B ω) - X ω) * f (X ω) + (outcome (B ω) - Y ω) * g (Y ω)) :=
      expectation_mono hmass hpoint
    _ = a * prior mass B + c * (expectation mass (fun _ ↦ 1) - prior mass B) +
        correction mass B X f + correction mass B Y g :=
      expectation_dual_expand mass B X Y f g a c
    _ = a * prior mass B + c * (1 - prior mass B) := by
      rw [hmass1, correction_eq_zero hX f, correction_eq_zero hY g]
      ring

end

end KiwiLean.S0512.General
