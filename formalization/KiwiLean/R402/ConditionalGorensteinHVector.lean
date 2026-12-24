import KiwiLean.R402.RegularLinearHilbertSeries
import KiwiLean.R402.CodimensionFourUnimodality

/-!
# R402 after a supplied regular linear Artinian reduction

The reduced algebra and each of its pieces are the actual ideal
quotient and graded images. Their Hilbert series is the given
numerator, and each parameter removes exactly one linear class.
If that actual reduction has the stated finite perfect Gorenstein
trace, the Artinian theorem applies to its whole numerator.

This is not a proof of existence of a regular linear system of
parameters or of Gorenstein preservation in a general graded ring.
-/

set_option autoImplicit false

namespace KiwiLean.R402.ConditionalGorensteinHVector

open Module
open R401.PencilCost R401.PencilNecessity
open RegularLinearGradedReduction RegularLinearHilbertSeries CodimensionFourUnimodality

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedAlgebra G]

/-- Build the reduced graded source from the true quotient images,
rather than assuming an identification with another algebra. -/
def reducedSource (generated : ∀ n, G 1 ^ n = G n) (xs : List A) (d : ℕ)
    (trace : (A ⧸ Ideal.ofList xs) →ₗ[K] K)
    (top : finrank K (quotientDegree G (Ideal.ofList xs) d) = 1)
    (perfect : ∀ a ≤ d,
      Set.InjOn (traceDual (quotientDegree G (Ideal.ofList xs) (d-a)) trace)
        (quotientDegree G (Ideal.ofList xs) a : Set (A ⧸ Ideal.ofList xs))) :
    GradedSource K (A ⧸ Ideal.ofList xs) d where
  piece := quotientDegree G (Ideal.ofList xs)
  piece_mul r s := by
    apply Submodule.mul_le.mpr
    intro a ha b hb
    obtain ⟨u,hu,eu⟩ := ha
    obtain ⟨v,hv,ev⟩ := hb
    refine ⟨u*v,SetLike.GradedMul.mul_mem hu hv,?_⟩
    change Ideal.Quotient.mk (Ideal.ofList xs) u * Ideal.Quotient.mk (Ideal.ofList xs) v = a*b
    exact congrArg₂ (· * ·) eu ev
  generated n := by
    unfold quotientDegree
    rw [← Submodule.map_pow, generated n]
  trace := trace
  top_dimension := top
  perfect := perfect

variable [CharZero K] [∀ n, Module.Finite K (G n)]

/-- Conditional companion: the specified parameter-length numerator
has a unimodal finite coefficient vector. The actual regular
sequence and perfect Artinian quotient data are explicit inputs. -/
theorem numerator_unimodal_of_supplied_regular_reduction
    (generated : ∀ n, G 1 ^ n = G n) (connected : finrank K (G 0) = 1)
    (xs : List A) [FiniteDimensional K (A ⧸ Ideal.ofList xs)]
    (linear : ∀ a ∈ xs, a ∈ G 1) (regular : RingTheory.Sequence.IsWeaklyRegular A xs)
    (embedding : finrank K (G 1) ≤ xs.length + 4) (d : ℕ)
    (trace : (A ⧸ Ideal.ofList xs) →ₗ[K] K)
    (top : finrank K (quotientDegree G (Ideal.ofList xs) d) = 1)
    (perfect : ∀ a ≤ d,
      Set.InjOn (traceDual (quotientDegree G (Ideal.ofList xs) (d-a)) trace)
        (quotientDegree G (Ideal.ofList xs) a : Set (A ⧸ Ideal.ofList xs)))
    (exhausted : quotientDegree G (Ideal.ofList xs) (d+1) = ⊥) :
    let h (n : ℕ) := PowerSeries.coeff n ((1 - PowerSeries.X)^xs.length * hilbertSeries G)
    (∀ i j, i ≤ j → j ≤ d/2 → h i ≤ h j) ∧
    (∀ i j, d/2 ≤ i → i ≤ j → j ≤ d → h j ≤ h i) ∧
    (∀ n, d < n → h n = 0) := by
  let S := reducedSource G generated xs d trace top perfect
  have codim : finrank K (S.piece 1) ≤ 4 := by
    have counts := quotientDegree_one_add_length G xs linear regular connected
    change finrank K (quotientDegree G (Ideal.ofList xs) 1) ≤ 4
    omega
  have main := graded_source_hilbert_unimodal S codim
  have h (n : ℕ) : PowerSeries.coeff n ((1 - PowerSeries.X)^xs.length * hilbertSeries G) =
      (finrank K (S.piece n) : ℤ) := by
    rw [← quotientHilbertSeries_regularLinear G xs linear regular, coeff_quotientHilbertSeries]
    rfl
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i j ij hj
    rw [h,h]
    exact_mod_cast main.1 i j ij hj
  · intro i j hi ij hj
    rw [h,h]
    exact_mod_cast main.2 i j hi ij hj
  · intro n above
    have shift : d+1+(n-(d+1)) = n := Nat.add_sub_of_le above
    have vanish : S.piece n = ⊥ := by
      have atTop : S.piece (d+1) = ⊥ := exhausted
      rw [← S.generated n, ← shift, pow_add, S.generated (d+1), atTop, Submodule.bot_mul]
    rw [h, vanish, finrank_bot]
    rfl

end

end KiwiLean.R402.ConditionalGorensteinHVector
