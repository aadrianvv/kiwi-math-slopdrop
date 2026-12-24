module

public import KiwiLean.R192.ResolventMonotonicity
public import KiwiLean.R192.ScalarMellinBeta
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

@[expose] public section

/-!
# R192 §3: the actual matrix resolvent integral

The same real unitary eigenbasis diagonalizes the matrix, its
complement, its odds, and all positive-parameter resolvents.
The two positive-definiteness assumptions put each eigenvalue in
`(0,1)`, so the exact scalar Beta representation applies.
Integrability first holds coordinatewise; the fixed linear map
that conjugates diagonal matrices then transports the finite
Bochner integral to the actual matrix space.

No random matrix law, expectation, mixed determinant, or
Tonelli exchange is used here.
-/

namespace KiwiLean.R192.SpectralResolventIntegral

open Matrix MeasureTheory Set
open R192.ResolventMonotonicity R192.ScalarMellinBeta
open scoped MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ} {B : Mat n}

/-- Apply the same real unitary diagonalization to arbitrary
diagonal values, as an actual real algebra homomorphism. -/
def frame (h : B.IsHermitian) : (Fin n → ℝ) →ₐ[ℝ] Mat n :=
  (Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary).toAlgEquiv.toAlgHom.comp
    (Matrix.diagonalAlgHom ℝ)

/-- Transport in this frame commutes with actual Bochner integration. -/
def frameLinear (h : B.IsHermitian) : (Fin n → ℝ) →L[ℝ] Mat n :=
  (frame h).toLinearMap.toContinuousLinearMap

theorem frame_apply (h : B.IsHermitian) (d : Fin n → ℝ) :
    frame h d = Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary (diagonal d) := rfl

theorem frameLinear_apply (h : B.IsHermitian) (d : Fin n → ℝ) :
    frameLinear h d = frame h d := rfl

theorem frame_eigenvalues (h : B.IsHermitian) : frame h h.eigenvalues = B := by
  rw [frame_apply]
  exact h.spectral_theorem.symm

theorem frame_complement (h : B.IsHermitian) :
    frame h (fun i => 1 - h.eigenvalues i) = 1 - B := by
  change frame h (1 - h.eigenvalues) = _
  rw [map_sub, map_one, frame_eigenvalues]

theorem eigenvalues_open_unit (hB : B.PosDef) (hC : (1-B).PosDef) (i : Fin n) :
    hB.isHermitian.eigenvalues i ∈ Ioo (0 : ℝ) 1 := by
  let h := hB.isHermitian
  refine ⟨hB.eigenvalues_pos i, ?_⟩
  have conjugated : (frame h (fun k => 1 - h.eigenvalues k)).PosDef := by
    rw [frame_complement]
    exact hC
  rw [frame_apply, Unitary.conjStarAlgAut_apply] at conjugated
  have diagonalPositive := (Unitary.isUnit_coe (U := h.eigenvectorUnitary)).posDef_star_right_conjugate_iff.mp conjugated
  exact sub_pos.mp ((Matrix.posDef_diagonal_iff.mp diagonalPositive) i)

private theorem frame_inv (h : B.IsHermitian) (d : Fin n → ℝ) (nonzero : ∀ i, d i ≠ 0)
    (unit : IsUnit (frame h d)) :
    frame h (fun i => (d i)⁻¹) = (frame h d)⁻¹ := by
  have product : frame h (fun i => (d i)⁻¹) * frame h d = 1 := by
    rw [← map_mul]
    have entries : ((fun i => (d i)⁻¹) * d) = 1 := by
      funext i
      exact inv_mul_cancel₀ (nonzero i)
    rw [entries, map_one]
  have inverse := Matrix.mul_nonsing_inv (frame h d) ((Matrix.isUnit_iff_isUnit_det _).mp unit)
  calc
    _ = frame h (fun i => (d i)⁻¹) * 1 := (mul_one _).symm
    _ = frame h (fun i => (d i)⁻¹) * (frame h d * (frame h d)⁻¹) := by rw [inverse]
    _ = _ := by rw [← mul_assoc, product, one_mul]

private theorem frame_denominator (h : B.IsHermitian) (r : ℝ) :
    frame h (fun i => h.eigenvalues i + r * (1 - h.eigenvalues i)) = denominator r B := by
  have entries : (fun i => h.eigenvalues i + r * (1 - h.eigenvalues i)) =
      r • (1 : Fin n → ℝ) + (1-r) • h.eigenvalues := by
    funext i
    change h.eigenvalues i + r * (1-h.eigenvalues i) = r * 1 + (1-r) * h.eigenvalues i
    ring
  rw [entries, map_add, map_smul, map_smul, map_one, frame_eigenvalues]
  rfl

/-- The project's actual fractional-linear matrix reweighting
equals the diagonal list of manuscript scalar resolvents in the
same frame. -/
theorem reweight_in_frame (hB : B.PosDef) (hC : (1-B).PosDef) {r : ℝ} (rpos : 0 < r) :
    reweight r B = frame hB.isHermitian (fun i => scalarResolvent r (hB.isHermitian.eigenvalues i)) := by
  let h := hB.isHermitian
  let d := fun i => h.eigenvalues i + r * (1 - h.eigenvalues i)
  have leOne : B ≤ 1 := Matrix.le_iff.mpr hC.posSemidef
  have dpos (i : Fin n) : 0 < d i :=
    let interval := eigenvalues_open_unit hB hC i
    add_pos interval.1 (mul_pos rpos (sub_pos.mpr interval.2))
  have unit : IsUnit (frame h d) := by
    rw [frame_denominator]
    exact (denominator_positive rpos hB.posSemidef.nonneg leOne).isUnit
  have inverse : (denominator r B)⁻¹ = frame h (fun i => (d i)⁻¹) := by
    rw [← frame_denominator h]
    exact (frame_inv h d (fun i => (dpos i).ne') unit).symm
  calc
    _ = B * (denominator r B)⁻¹ := reweight_eq_fraction rpos hB.posSemidef.nonneg leOne
    _ = frame h h.eigenvalues * frame h (fun i => (d i)⁻¹) := by rw [frame_eigenvalues, inverse]
    _ = _ := by
      rw [← map_mul]
      congr 1

/-- The actual matrix odds `B(I-B)⁻¹`. -/
def odds (B : Mat n) : Mat n := B * (1-B)⁻¹

theorem odds_in_frame (hB : B.PosDef) (hC : (1-B).PosDef) :
    odds B = frame hB.isHermitian (fun i => hB.isHermitian.eigenvalues i / (1-hB.isHermitian.eigenvalues i)) := by
  let h := hB.isHermitian
  let d := fun i => 1 - h.eigenvalues i
  have unit : IsUnit (frame h d) := by
    rw [frame_complement]
    exact hC.isUnit
  have inverse : (1-B)⁻¹ = frame h (fun i => (d i)⁻¹) := by
    rw [← frame_complement h]
    exact (frame_inv h d (fun i => (sub_pos.mpr (eigenvalues_open_unit hB hC i).2).ne') unit).symm
  calc
    _ = B * (1-B)⁻¹ := rfl
    _ = frame h h.eigenvalues * frame h (fun i => (d i)⁻¹) := by rw [frame_eigenvalues, inverse]
    _ = _ := by
      rw [← map_mul]
      congr 1

theorem odds_posDef (hB : B.PosDef) (hC : (1-B).PosDef) : (odds B).PosDef := by
  rw [odds_in_frame hB hC, frame_apply, Unitary.conjStarAlgAut_apply]
  apply (Unitary.isUnit_coe (U := hB.isHermitian.eigenvectorUnitary)).posDef_star_right_conjugate_iff.mpr
  apply Matrix.posDef_diagonal_iff.mpr
  intro i
  have interval := eigenvalues_open_unit hB hC i
  exact div_pos interval.1 (sub_pos.mpr interval.2)

theorem cfc_in_frame (h : B.IsHermitian) (f : ℝ → ℝ) :
    cfc f B = frame h (fun i => f (h.eigenvalues i)) := by
  rw [h.cfc_eq, frame_apply]
  rfl

/-- The real matrix power means Mathlib's `CFC.rpow`, not a
replacement name for the desired diagonal formula. -/
theorem rpow_odds_in_frame (hB : B.PosDef) (hC : (1-B).PosDef) (β : ℝ) :
    CFC.rpow (odds B) β =
      frame hB.isHermitian (fun i => (hB.isHermitian.eigenvalues i / (1-hB.isHermitian.eigenvalues i)) ^ β) := by
  let h := hB.isHermitian
  let f := fun x : ℝ => x / (1-x)
  have positive (x : ℝ) (hx : x ∈ spectrum ℝ B) : x ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨i, rfl⟩ := h.spectrum_real_eq_range_eigenvalues ▸ hx
    exact eigenvalues_open_unit hB hC i
  have continuous : ContinuousOn f (spectrum ℝ B) :=
    continuousOn_id.div (continuousOn_const.sub continuousOn_id)
      (fun x hx => (sub_pos.mpr (positive x hx).2).ne')
  have odds_eq : odds B = cfc f B := by
    rw [odds_in_frame hB hC, cfc_in_frame h]
  rw [odds_eq, CFC.rpow_eq_pow,
    CFC.cfc_rpow (fun x hx => div_pos (positive x hx).1 (sub_pos.mpr (positive x hx).2))
      continuous h.isSelfAdjoint, cfc_in_frame h]

private def spectralKernel (h : B.IsHermitian) (β r : ℝ) : Fin n → ℝ :=
  fun i => r ^ (β - 1) * scalarResolvent r (h.eigenvalues i)

private theorem integrable_spectralKernel (hB : B.PosDef) (hC : (1-B).PosDef) {β : ℝ}
    (βpos : 0 < β) (βlt : β < 1) :
    IntegrableOn (spectralKernel hB.isHermitian β) (Ioi (0 : ℝ)) := by
  apply Integrable.of_eval
  intro i
  have interval := eigenvalues_open_unit hB hC i
  exact integrableOn_resolventKernel βpos βlt interval.1 interval.2

private theorem frame_spectralKernel (hB : B.PosDef) (hC : (1-B).PosDef) (β r : ℝ)
    (rpos : 0 < r) :
    frameLinear hB.isHermitian (spectralKernel hB.isHermitian β r) =
      r ^ (β - 1) • reweight r B := by
  rw [reweight_in_frame hB hC rpos, frameLinear_apply, ← map_smul]
  rfl

theorem integrableOn_matrix_resolvent (hB : B.PosDef) (hC : (1-B).PosDef) {β : ℝ}
    (βpos : 0 < β) (βlt : β < 1) :
    IntegrableOn (fun r => r ^ (β - 1) • reweight r B) (Ioi (0 : ℝ)) := by
  have finite : IntegrableOn (fun r => frameLinear hB.isHermitian (spectralKernel hB.isHermitian β r))
      (Ioi (0 : ℝ)) :=
    (frameLinear hB.isHermitian).integrable_comp (integrable_spectralKernel hB hC βpos βlt)
  exact finite.congr_fun (fun r hr => frame_spectralKernel hB hC β r hr) measurableSet_Ioi

/-- The actual pointwise R192 §3 spectral lift, before any
multilinearity, independence, or exchange of integrals. -/
theorem rpow_odds_eq_resolvent_integral (hB : B.PosDef) (hC : (1-B).PosDef) {β : ℝ}
    (βpos : 0 < β) (βlt : β < 1) :
    CFC.rpow (odds B) β =
      (Real.sin (Real.pi * β) / Real.pi) •
        (∫ r in Ioi (0 : ℝ), r ^ (β - 1) • reweight r B) := by
  let h := hB.isHermitian
  let c := Real.sin (Real.pi * β) / Real.pi
  have finite := integrable_spectralKernel hB hC βpos βlt
  have entries : (fun i => (h.eigenvalues i / (1-h.eigenvalues i))^β) =
      c • (∫ r in Ioi (0 : ℝ), spectralKernel h β r) := by
    funext i
    have interval := eigenvalues_open_unit hB hC i
    change _ = c * ((∫ r in Ioi (0 : ℝ), spectralKernel h β r) i)
    rw [eval_integral (fun k => finite.eval k) i]
    exact scalar_resolvent_representation βpos βlt interval.1 interval.2
  calc
    _ = frameLinear h (fun i => (h.eigenvalues i / (1-h.eigenvalues i))^β) :=
      rpow_odds_in_frame hB hC β
    _ = c • frameLinear h (∫ r in Ioi (0 : ℝ), spectralKernel h β r) := by rw [entries, map_smul]
    _ = _ := by
      rw [← (frameLinear h).integral_comp_comm finite]
      exact congrArg (c • ·) (setIntegral_congr_fun measurableSet_Ioi
        (fun r hr => frame_spectralKernel hB hC β r hr))

end

end KiwiLean.R192.SpectralResolventIntegral
