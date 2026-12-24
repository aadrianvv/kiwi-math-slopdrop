import DivisorEvalEmbedding
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

namespace KiwiLean.P3a
open KiwiP3a
open Polynomial
open scoped IntermediateField

/-- A nonzero root of a polynomial over the integers with constant
coefficient one has an integral reciprocal. -/
theorem integral_inv_of_normalized_root {K : Type*} [Field K]
    (Q : ℤ[X]) (hQ : Q.coeff 0 = 1) {y : K} (hy : y ≠ 0)
    (hroot : Q.eval₂ (algebraMap ℤ K) y = 0) : IsIntegral ℤ y⁻¹ := by
  let : Invertible y := invertibleOfNonzero hy
  refine ⟨Q.reverse, ?_, ?_⟩
  · rw [Monic, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero (by simp [hQ]), hQ]
  · simpa [invOf_eq_inv] using (eval₂_reverse_eq_zero_iff (algebraMap ℤ K) y Q).2 hroot

/-- A nonzero outcome at any finite depth forces integrality of the anchor
reciprocal. Thus Kronecker applies to every potentially surviving anchor. -/
theorem integral_inv_of_divisorEval_ne_zero {K J : Type*} [Field K] [CharZero K] [Fintype J]
    (Q : ℤ[X]) (hQ : Q.coeff 0 = 1)
    {k m : ℕ} (hk : 0 < k) (w : J → ℕ) (hw : ∀ i, k < w i)
    (r : K → K) (hr : ∀ x, (r x)^k = x)
    {a : K} (ha : a ≠ 0) {d : ℕ}
    (h : divisorEval r w (fun z => (Q.map (algebraMap ℤ K)).rootMultiplicity z) m d a ≠ 0) :
    IsIntegral ℤ a⁻¹ := by
  obtain ⟨y,b,c,hb,hc,he,hn⟩ := divisorEval_nonzero_witness hk r hr w hw _ d a h
  have hy : y ≠ 0 := by
    intro hy
    rw [hy,zero_pow hb.ne'] at he
    exact (pow_ne_zero _ ha) he.symm
  have hroot : (Q.map (algebraMap ℤ K)).IsRoot y := by
    by_contra ht
    exact hn (by rw [rootMultiplicity_eq_zero ht, Nat.cast_zero])
  have hi := integral_inv_of_normalized_root Q hQ hy (by simpa [IsRoot,eval_map] using hroot)
  apply IsIntegral.of_pow hc
  rw [inv_pow a c, ← he, ← inv_pow]
  exact hi.pow b

/-- A nontorsion element whose reciprocal is integral in an algebraic
extension of ℚ admits a complex embedding taking it inside the open disk. -/
theorem exists_disk_embedding_of_integral_inv {K : Type*} [Field K] [Algebra ℚ K]
    [Algebra.IsAlgebraic ℚ K] {a : K} (ha : a ≠ 0)
    (hnt : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) (hint : IsIntegral ℤ a⁻¹) :
    ∃ e : K →ₐ[ℚ] ℂ, ‖e a‖ < 1 := by
  let E := ℚ⟮a⟯
  let x : E := ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩
  have hfd := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := ℚ) a)
  let : NumberField E := by
    refine @NumberField.mk E _ inferInstance ?_
    convert hfd using 1
    change @Algebra.toModule ℚ E _ _ DivisionRing.toRatAlgebra =
      @Algebra.toModule ℚ E _ _ E.algebra'
    exact congrArg (fun A : Algebra ℚ E => @Algebra.toModule ℚ E _ _ A) (Subsingleton.elim _ _)
  have hx : x ≠ 0 := fun h => ha (congrArg Subtype.val h)
  have hi : IsIntegral ℤ x⁻¹ := by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ E K) (algebraMap E K).injective).mp
    simpa [map_inv₀] using hint
  have he : ∃ f : E →+* ℂ, 1 < ‖f x⁻¹‖ := by
    by_contra! h
    obtain ⟨n,hn,heq⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one E ℂ
      (inv_ne_zero hx) hi h
    have H := congrArg Subtype.val heq
    change a⁻¹ ^ n = 1 at H
    exact hnt n hn (by rw [inv_pow, inv_eq_one] at H; exact H)
  obtain ⟨f,hf⟩ := he
  let : Algebra E ℂ := f.toAlgebra
  let : IsScalarTower ℚ E ℂ := IsScalarTower.of_algebraMap_eq fun t =>
    (f.toRatAlgHom.commutes t).symm
  let : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let g : K →ₐ[E] ℂ := IsAlgClosed.lift
  refine ⟨g.restrictScalars ℚ, ?_⟩
  have hg : g a = f x := g.commutes x
  change ‖g a‖ < 1
  rw [hg]
  rw [map_inv₀, norm_inv] at hf
  exact (one_lt_inv_iff₀.mp hf).2

#print axioms integral_inv_of_divisorEval_ne_zero
#print axioms exists_disk_embedding_of_integral_inv
end KiwiLean.P3a
