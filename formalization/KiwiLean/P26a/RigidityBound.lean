module

public import KiwiLean.P26a.EdgeCount
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

public section

/-!
# The generic rigidity and face-number bounds

An infinite transcendence basis supplies generic real coordinates for
every finite graph. Thus the incidence rank bound applies without a
placement hypothesis. The remaining face-ring input is exactly the one
used in the base case of the rigidity induction.
-/

set_option autoImplicit false

namespace KiwiLean.P26a

open Cardinal RigidityMatrix

universe u

variable {V : Type u} [Fintype V]

/-- Every finite set of vertices admits a generic real placement. -/
theorem RigidityMatrix.exists_generic (V : Type u) [Fintype V] (m : ℕ) :
    ∃ p : V → Fin m → ℝ, Generic p := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' ℚ ℝ
  have inf : Infinite ι := by
    constructor
    intro fin
    let B := Algebra.adjoin ℚ (Set.range x)
    have small : #B ≤ ℵ₀ := by
      rw [← mk_congr hx.1.aevalEquiv.toEquiv]
      exact MvPolynomial.cardinalMk_le_max.trans
        (sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl)
    have alg : Algebra.IsAlgebraic B ℝ := hx.isAlgebraic
    exact (aleph0_lt_mk (α := ℝ)).not_ge
      ((Algebra.IsAlgebraic.cardinalMk_le_max B ℝ).trans (max_le small le_rfl))
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (V × Fin m)
  let e := Infinite.natEmbedding ι
  exact ⟨fun v i => x (e (f (v,i))), hx.1.comp (e ∘ f) (e.injective.comp hf)⟩

namespace FaceRing

variable [DecidableEq V] {Δ : Complex V} {d : ℕ}

theorem edge_bound (input : FaceRingInput.{u}) (hd : 5 ≤ d)
    (h : Complex.HomologySphere d Δ) (small : Δ.Small) :
    (d+1) * Fintype.card V ≤ Δ.edgeCount + (d+2).choose 2 := by
  obtain ⟨p, hp⟩ := exists_generic V (d+1)
  exact edge_bound_of_rigid (rigidity input hd h small p hp)

theorem rigidity_and_bound (input : FaceRingInput.{u}) (hd : 5 ≤ d)
    (h : Complex.HomologySphere d Δ) (small : Δ.Small) :
    GenericallyRigid Δ.Edge (d+1) ∧ (d+1) * Fintype.card V - (d+2).choose 2 ≤ Δ.edgeCount :=
  ⟨rigidity input hd h small, Nat.sub_le_iff_le_add.mpr (edge_bound input hd h small)⟩

theorem six_bound (input : FaceRingInput.{u})
    (h : Complex.HomologySphere 5 Δ) (small : Δ.Small) :
    6 * Fintype.card V - 21 ≤ Δ.edgeCount := by
  exact (rigidity_and_bound input le_rfl h small).2

#print axioms RigidityMatrix.exists_generic
#print axioms rigidity_and_bound
#print axioms six_bound

end FaceRing
end KiwiLean.P26a
