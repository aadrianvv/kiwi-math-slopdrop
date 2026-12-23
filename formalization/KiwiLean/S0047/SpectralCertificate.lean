import KiwiLean.S0047.ClassSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Exact cut certificates for positivity of character scalar products. Character-table
entries and tests are integral. The character of the target need only be read on a cut:
its full squared norm is supplied by irreducible character orthogonality. -/
namespace KiwiLean.S0047
open Module Equiv Finset
noncomputable section

def correlation {ι : Type*} (s : Finset ι) (w : ι → ℕ) (f g : ι → ℤ) : ℤ :=
  ∑ i ∈ s, (w i : ℤ) * f i * g i

def energy {ι : Type*} (s : Finset ι) (w : ι → ℕ) (f : ι → ℤ) : ℤ :=
  ∑ i ∈ s, (w i : ℤ) * (f i)^2

theorem correlation_sq_le {ι : Type*} (s : Finset ι) (w : ι → ℕ) (f g : ι → ℤ) :
    (correlation s w f g)^2 ≤ energy s w f * energy s w g := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _; positivity
  · intro i _; positivity
  · intro i _; exact le_of_eq (by ring)

/-- Positivity using only two residual energies and a partial scalar product.
No square roots, division or randomized checks enter the sufficiency test. -/
theorem positive_of_prefix {ι : Type*} [DecidableEq ι] {s t : Finset ι} (ht : t ⊆ s)
    (w : ι → ℕ) (f g : ι → ℤ)
    (p : 0 < correlation t w f g)
    (gap : (energy s w f - energy t w f) * (energy s w g - energy t w g) <
      (correlation t w f g)^2) : 0 < correlation s w f g := by
  have split (a : ι → ℤ) : ∑ i ∈ s \ t, a i = (∑ i ∈ s, a i) - ∑ i ∈ t, a i := by
    exact eq_sub_of_add_eq (Finset.sum_sdiff ht)
  have hc : correlation (s\t) w f g = correlation s w f g - correlation t w f g := split _
  have hf : energy (s\t) w f = energy s w f - energy t w f := split _
  have hg : energy (s\t) w g = energy s w g - energy t w g := split _
  have h := correlation_sq_le (s\t) w f g
  rw [hc, hf, hg] at h
  by_contra! hno
  have hab : correlation t w f g ≤ -(correlation s w f g - correlation t w f g) := by omega
  have hsq := pow_le_pow_left₀ p.le hab 2
  nlinarith

private theorem inv_character_perm {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) (g : Equiv.Perm (Fin n)) :
    ρ.character g⁻¹ = ρ.character g := by
  have e : IsConj g⁻¹ g := Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv g)
  obtain ⟨s,hs⟩ := isConj_iff.mp e
  have h := ρ.char_conj g⁻¹ s
  rw [hs] at h
  exact h.symm

/-- The target norm needed for the compressed test is exactly n!, without reading the whole row. -/
theorem irreducible_integer_energy {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (τ : Representation ℂ (Equiv.Perm (Fin n)) W) [τ.IsIrreducible]
    (t : Multiset ℕ → ℤ) (ht : ∀ u ∈ reducedCycleTypes n, (t u : ℂ) = τ.character (cycleRep n u)) :
    energy (reducedCycleTypes n) (classSize n) t = n.factorial := by
  classical
  let _ : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) := invertibleOfNonzero (by
    simp [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial_ne_zero])
  have h := Representation.char_orthonormal τ τ
  rw [ite_eq_left ⟨Representation.Equiv.refl τ⟩, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin] at h
  have hsum : ∑ g : Equiv.Perm (Fin n), τ.character g * τ.character g = (n.factorial:ℂ) := by
    simp_rw [inv_character_perm τ] at h
    calc
      _ = (n.factorial:ℂ) * ((n.factorial:ℂ)⁻¹ * ∑ g : Equiv.Perm (Fin n), τ.character g * τ.character g) := by
        rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), one_mul]
      _ = _ := by rw [h, mul_one]
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [← hsum, sum_by_cycleType (fun g => τ.character g * τ.character g)]
  · unfold energy
    push_cast
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [ht u hu, nsmul_eq_mul, pow_two]
  · intro g h e
    obtain ⟨s,rfl⟩ := isConj_iff.mp e
    rw [Representation.char_conj]

/-- Compressed test for an actual signed-square Hom rank. The source row records *twice* the
signed-square character, so neither the computation nor the hypothesis has an integer division. -/
theorem signed_rank_pos_of_prefix {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) (τ : Representation ℂ (Equiv.Perm (Fin n)) W)
    [τ.IsIrreducible] (positive : Bool) (x y : Multiset ℕ → ℤ)
    (hx : ∀ u ∈ reducedCycleTypes n, (x u : ℂ) =
      (ρ.character (cycleRep n u))^2 + flipSign ℂ positive * ρ.character ((cycleRep n u)^2))
    (hy : ∀ u ∈ reducedCycleTypes n, (y u : ℂ) = τ.character (cycleRep n u))
    (cut : Finset (Multiset ℕ)) (hp : cut ⊆ reducedCycleTypes n)
    (pos : 0 < correlation cut (classSize n) x y)
    (gap : (energy (reducedCycleTypes n) (classSize n) x - energy cut (classSize n) x) *
      (n.factorial - energy cut (classSize n) y) < (correlation cut (classSize n) x y)^2) :
    0 < finrank ℂ (Representation.IntertwiningMap τ (signedSquare ρ positive).toRepresentation) := by
  classical
  let _ : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) := invertibleOfNonzero (by
    simp [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial_ne_zero])
  rw [← irreducible_integer_energy τ y hy] at gap
  have h := positive_of_prefix hp (classSize n) x y pos gap
  have hsum : (correlation (reducedCycleTypes n) (classSize n) x y : ℂ) ≠ 0 := by
    exact_mod_cast h.ne'
  by_contra! hn
  have hv := signedSquare_rank_cycle_sum ρ τ positive
  have hz : finrank ℂ (Representation.IntertwiningMap τ (signedSquare ρ positive).toRepresentation) = 0 := Nat.eq_zero_of_le_zero hn
  rw [hz, Nat.cast_zero] at hv
  have he : (∑ u ∈ reducedCycleTypes n,
      classSize n u • ((2:ℂ)⁻¹ * ((ρ.character (cycleRep n u))^2 + flipSign ℂ positive *
        ρ.character ((cycleRep n u)^2)) * τ.character (cycleRep n u)⁻¹)) =
      (2:ℂ)⁻¹ * (correlation (reducedCycleTypes n) (classSize n) x y : ℂ) := by
    unfold correlation
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hx u hu, hy u hu, inv_character_perm τ, nsmul_eq_mul]
    ring
  rw [he] at hv
  exact (mul_ne_zero (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n))
    (mul_ne_zero (by norm_num) hsum)) hv.symm

#print axioms positive_of_prefix
#print axioms irreducible_integer_energy
#print axioms signed_rank_pos_of_prefix
end
end KiwiLean.S0047
