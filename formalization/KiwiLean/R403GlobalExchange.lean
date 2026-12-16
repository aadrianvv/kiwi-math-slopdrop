import KiwiLean.R403ExchangeColumns

/-!
# R403: global exchange and inheritance of twisted covariance

The comparison bound on almost every fibre is promoted to an operator
norm bound on the full section space. Thus the global polar construction
commutes even with the operators mixing different tangent frequencies.
-/

open Filter MeasureTheory SchwartzMap FourierTransform TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Trace

variable {L H F : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

abbrev EndSec (L H : Type*) [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  Sections L H →L[ℂ] Sections L H

/-- This is a joint commutant of the four original fields, not of the
unknown exchange. Operators in this commutant need not be decomposable. -/
def Central (C A D M X : EndSec L H) : Prop :=
  Commute X C ∧ Commute X A ∧ Commute X D ∧ Commute X M

structure GlobalExchange (C A D M V : EndSec L H) : Prop where
  initial : star V * V = A
  final : V * star V = D
  commute : ∀ X, Central C A D M X → Commute X V
  localOp : Local V
  localAdj : Local (star V)

variable {C A D N V : EndSec L H}

theorem exchange_of_bounds {c a d m : L → H →L[ℂ] H}
    (hc : Acts C c) (ha : Acts A a) (hd : Acts D d) (hm : Acts N m)
    (hc' : ∀ s, IsStarProjection (c s)) (ha' : ∀ s, IsStarProjection (a s))
    (hd' : ∀ s, IsStarProjection (d s)) (hm' : ∀ s, IsStarProjection (m s))
    (ho : ∀ s, c s * a s = 0) (ho' : ∀ s, c s * d s = 0)
    {γ : ℝ} (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hb : ∀ᵐ s, ‖c s + a s - m s‖ ≤ γ ∧ ‖c s + d s - m s‖ ≤ γ) :
    ∃ V, GlobalExchange C A D N V := by
  obtain ⟨V, h₁, h₂, hv⟩ := hilbert_projection_exchange hlt (hc.projection hc')
    (ha.projection ha') (hd.projection hd') (hm.projection hm')
    (hc.orthogonal ha ho) (hc.orthogonal hd ho')
    (hc.bound ha hm hγ (hb.mono fun _ h ↦ h.1)) (hc.bound hd hm hγ (hb.mono fun _ h ↦ h.2))
  have hcomm (X : EndSec L H) (h : Central C A D N X) : Commute X V :=
    hv X h.2.2.2 (h.1.add_right h.2.1) (h.1.add_right h.2.2.1) h.2.1 h.2.2.1
  have hs (X : EndSec L H) (φ : 𝓢(L, ℂ)) (hx : Scalar X φ) : Central C A D N X :=
    ⟨hc.commute_scalar hx, ha.commute_scalar hx, hd.commute_scalar hx, hm.commute_scalar hx⟩
  refine ⟨V, h₁, h₂, hcomm, fun X φ h ↦ hcomm X (hs X φ h), ?_⟩
  intro X φ hx
  have hstar {Y : EndSec L H} (hy : IsStarProjection Y) (h : Commute X Y) : Commute (star X) Y :=
    Commute.star_left (by rw [hy.isSelfAdjoint.star_eq]; exact h)
  obtain ⟨hC, hA, hD, hN⟩ := hs X φ hx
  exact Commute.star_right (hcomm (star X)
    ⟨hstar (hc.projection hc') hC, hstar (ha.projection ha') hA,
     hstar (hd.projection hd') hD, hstar (hm.projection hm') hN⟩)

/-- Inputs involving only the pre-exchange cutoffs and phase maps. X_i is
the multiplier in the frequency representation of the ambient Hilbert
space; R_i is the spatial multiplier in the invariant Hilbert space. -/
structure Twists (C A D M : EndSec L H) (J U : Sections L F →L[ℂ] Sections L H) (v : F) where
  B : ℕ → L → F
  B' : ℕ → L → F
  continuous_B : ∀ i, Continuous (B i)
  continuous_B' : ∀ i, Continuous (B' i)
  dense_B : DenseRange (fun i ↦ B i 0)
  dense_B' : ∀ x, DenseRange (fun i ↦ B' i x)
  lengths : ∀ i x, ‖B' i x‖ = ‖B i 0‖
  R : ℕ → EndSec L F
  acts : ∀ i (φ : 𝓢(L, ℂ)), ∀ᵐ x, R i (packet φ v) x = φ x • B i x
  adjoint_acts : ∀ i (ψ : 𝓢(L, ℂ)), ∀ᵐ x, star (R i) (packet ψ v) x = ψ x • B' i x
  X : ℕ → EndSec L H
  central : ∀ i, Central C A D M (X i)
  inclusion : ∀ i (f : Sections L F), J (𝓕⁻ (R i f)) = X i (J (𝓕⁻ f))
  phase : ∀ i (g : Sections L H), 𝓕 (ContinuousLinearMap.adjoint U (X i g)) =
    R i (𝓕 (ContinuousLinearMap.adjoint U g))

/-- The covariance used by the trace identity follows by commutation of
the original operators, without assuming any property of the polar field. -/
def Twists.inheritCovariance {J U : Sections L F →L[ℂ] Sections L H} {v : F}
    (B : Twists C A D N J U v) (hv : GlobalExchange C A D N V) :
    Covariance (compress J U V) v where
  B := B.B
  D := B.B'
  continuous_B := B.continuous_B
  continuous_D := B.continuous_B'
  dense_B := B.dense_B
  dense_D := B.dense_B'
  lengths := B.lengths
  R := B.R
  acts := B.acts
  adjoint_acts := B.adjoint_acts
  commutes := by
    intro i f
    have hc : ∀ z, V (B.X i z) = B.X i (V z) := fun z ↦ by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, (hv.commute _ (B.central i)).eq]
    simp only [compress, ContinuousLinearMap.comp_apply, B.inclusion, hc, B.phase]

#print axioms exchange_of_bounds
#print axioms Twists.inheritCovariance
end KiwiLean.R403.Trace
