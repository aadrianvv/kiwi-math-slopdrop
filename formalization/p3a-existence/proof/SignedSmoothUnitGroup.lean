import SUnitProjectiveAdapter
import Mathlib.Data.Nat.Factorization.Basic

namespace KiwiLean.P3a
open scoped BigOperators

noncomputable def integerUnit (z : ℤ) : ℚˣ :=
  if hz : z=0 then 1 else Units.mk0 (z:ℚ) (by exact_mod_cast hz)

theorem integerUnit_val (z : ℤ) (hz : z≠0) : (integerUnit z:ℚ)=(z:ℚ) := by
  simp [integerUnit,hz]

noncomputable def signedSmoothGenerators (S : Finset ℕ) : Finset ℚˣ :=
  insert (-1) (S.image (fun p : ℕ => integerUnit (p:ℤ)))

noncomputable def signedSmoothGroup (S : Finset ℕ) : Subgroup ℚˣ :=
  Subgroup.closure (↑(signedSmoothGenerators S) : Set ℚˣ)

theorem signedSmoothGroup_fg (S : Finset ℕ) : (signedSmoothGroup S).FG :=
  (Subgroup.fg_iff _).mpr ⟨_,rfl,(signedSmoothGenerators S).finite_toSet⟩

theorem positive_smooth_integerUnit_mem (S : Finset ℕ) (n : ℕ) (hn : n≠0)
    (hs : n.primeFactors⊆S) : integerUnit (n:ℤ) ∈ signedSmoothGroup S := by
  classical
  have H (p : ℕ) (hp : p∈n.primeFactors) : integerUnit (p:ℤ)∈signedSmoothGroup S :=
    Subgroup.subset_closure (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hs hp)))
  have ht : (∏ p∈n.primeFactors,(integerUnit (p:ℤ))^(n.factorization p))∈signedSmoothGroup S :=
    Subgroup.prod_mem _ (fun p hp => Subgroup.pow_mem _ (H p hp) _)
  have he : integerUnit (n:ℤ) = ∏ p∈n.primeFactors,(integerUnit (p:ℤ))^(n.factorization p) := by
    apply Units.ext
    change (integerUnit (n:ℤ):ℚ) = Units.coeHom ℚ (∏ p∈n.primeFactors,(integerUnit (p:ℤ))^(n.factorization p))
    rw [integerUnit_val _ (by exact_mod_cast hn),map_prod]
    simp only [map_pow,Units.coeHom_apply]
    have hprod : (∏ p∈n.primeFactors,(integerUnit (p:ℤ):ℚ)^(n.factorization p)) =
        ∏ p∈n.primeFactors,(p:ℚ)^(n.factorization p) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [integerUnit_val _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero),Int.cast_natCast]
    rw [hprod,Int.cast_natCast]
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
  rwa [←he] at ht

theorem signed_smooth_integerUnit_mem (S : Finset ℕ) (z : ℤ) (hz : z≠0)
    (hS : z.natAbs.primeFactors⊆S) : integerUnit z∈signedSmoothGroup S := by
  have hpos := positive_smooth_integerUnit_mem S z.natAbs (by omega) hS
  have hn : (-1:ℚˣ)∈signedSmoothGroup S := Subgroup.subset_closure (Finset.mem_insert_self _ _)
  by_cases h : 0≤z
  · have H : (z.natAbs:ℤ)=z := Int.natAbs_of_nonneg h
    simpa [H] using hpos
  · have H : (z.natAbs:ℤ)=-z := by omega
    have H' : integerUnit z=(-1:ℚˣ)*integerUnit (z.natAbs:ℤ) := by
      apply Units.ext
      rw [Units.val_mul,integerUnit_val _ hz,integerUnit_val _ (by omega),H]
      simp
    rw [H']
    exact Subgroup.mul_mem _ hn hpos

#print axioms signed_smooth_integerUnit_mem
end KiwiLean.P3a
