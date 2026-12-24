import KiwiLean.P15c.Star

/-! # Sharp discrepancy for digital nets and sequences

The quantity `star` is unnormalized, so for N points it equals N times
the usual star discrepancy. The points are indexed and may coincide.
The digit permutations can vary with both the position and coordinate. -/
namespace KiwiLean.P15c
open Filter
noncomputable section

variable {V F : Type} [Fintype V] [Field F] [Fintype F] [AddCommGroup V] [Module F V] {s d m q t : ℕ}
    {c : Fin s → ℕ → Module.Dual F V} {σ : (Fin s × ℕ) → F ≃ Fin q}
    {P : V → Fin s → ℝ}

/-- The first m digits specify a closed cell of width q⁻ᵐ. The upper endpoint
is allowed, accounting for an infinite tail of maximal digits. -/
def NetDigits (m : ℕ) (c : Fin s → ℕ → Module.Dual F V)
    (σ : (Fin s × ℕ) → F ≃ Fin q) (P : V → Fin s → ℝ) : Prop :=
  ∀ x j, digitalPoint m c σ x j ≤ P x j ∧
    P x j ≤ digitalPoint m c σ x j + 1 / (q:ℝ)^m ∧ P x j < 1

omit [Fintype F] in
private theorem grid_bound (hs : 3 ≤ s) (hq : 2 ≤ q)
    (hv : Fintype.card V = q^m) (digits : NetDigits m c σ P) :
    StarBound (digitalPoint m c σ) ((q:ℝ)^m) ((1+2*s)*star P) := by
  have h := star_bound P
  rw [hv, Nat.cast_pow] at h
  exact h.truncated (by omega) (one_le_pow₀ (Nat.one_le_cast.mpr (by omega)))
    (fun x j => (digits x j).2.2) (fun x j => (digits x j).1) (fun x j => (digits x j).2.1)

/-- Theorem (1), with an explicit constant depending only on s and q. -/
theorem digital_net (hs : 3 ≤ s) (hq : 2 ≤ q) (hf : Fintype.card F = q)
    (hv : Fintype.card V = q^m) (ht : Quality F c m t) (digits : NetDigits m c σ P) :
    max ((q:ℝ)^t) (((m:ℝ)/((t:ℝ)+1)^2)^(s-1)) ≤
      jointConst s q * ((1+2*s)*star P) := by
  let : NeZero q := ⟨by omega⟩
  exact net_joint hs hq hf hv ht (grid_bound hs hq hv digits)

/-- Uniform lower bound for arbitrary generating matrices. -/
theorem digital_net_uniform (hs : 3 ≤ s) (hq : 2 ≤ q) (hf : Fintype.card F = q)
    (hv : Fintype.card V = q^m) (hm : 1 ≤ m) (digits : NetDigits m c σ P) :
    ((m:ℝ)/(1+Real.log m)^2)^(s-1) ≤ logConst s q * ((1+2*s)*star P) := by
  let : NeZero q := ⟨by omega⟩
  exact net_general hs hq hf hv hm (grid_bound hs hq hv digits)

def prefixStar (U : ℕ → Fin d → ℝ) (n : ℕ) := star (fun i : Fin n => U i.val)

lemma prefix_bound (U : ℕ → Fin d → ℝ) (n : ℕ) :
    StarBound (fun i : Fin n => U i.val) n (prefixStar U n) := by
  simpa only [Fintype.card_fin,prefixStar] using star_bound (fun i : Fin n => U i.val)

variable {C : Fin d → ℕ → ℕ → F} {ρ : (Fin d × ℕ) → F ≃ Fin q}
    {τ : ℕ → F ≃ Fin q} {U : ℕ → Fin d → ℝ}

theorem digital_sequence_bounded (hq : 2 ≤ q) (hd : 2 ≤ d) (hf : Fintype.card F = q)
    (digits : SequenceDigits C ρ τ U) (hp : ∀ i j, U i j < 1)
    (hc : ∀ n : ℕ, PrefixIndependent F (seqForms C n) n t) :
    ∃ᶠ n : ℕ in atTop, (Real.log n)^d ≤ sequenceConst q d t * prefixStar U n :=
  sequence_bounded hq hd hf digits hp (prefix_bound U) hc

theorem digital_sequence_general (hq : 2 ≤ q) (hd : 2 ≤ d) (hf : Fintype.card F = q)
    (digits : SequenceDigits C ρ τ U) (hp : ∀ i j, U i j < 1) :
    ∃ᶠ n : ℕ in atTop,
      (Real.log n / (Real.log (Real.log n))^2)^d ≤ sequenceLogConst q d * prefixStar U n :=
  sequence_general hq hd hf digits hp (prefix_bound U)

#print axioms exists_quality
#print axioms digital_net
#print axioms digital_net_uniform
#print axioms digital_sequence_bounded
#print axioms digital_sequence_general
end
end KiwiLean.P15c
