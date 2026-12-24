module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# R189: rank-one geometry of a matched peel

This file formalizes the transverse/longitudinal split used in (9) of R189
`PROOF.md` and the integral-dual identities in its §3 (also `SMALL-PEELS.md`
§2.2), and the quadratic completion in (11). It does not formalize
Gaussian Poisson summation, the winding sum or
the existence of the short or long vectors. In particular it proves neither
the coarse existence bound `C n^1441` nor the stronger
`C_ε n^(16+ε)`; reverse Minkowski is an additional initialization input to
the latter, not to the coarse proof or to any lemma here.
-/

namespace KiwiLean.R189.MatchedProjection

open scoped InnerProductSpace
open LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal complement of the peeling vector, considered as a ℤ-submodule
of the real ambient space so that intersecting with a lattice is literal. -/
noncomputable def normalPlane (v : E) : Submodule ℤ E :=
  ((innerₗ E v).ker).restrictScalars ℤ

theorem mem_normalPlane {v x : E} : x ∈ normalPlane v ↔ ⟪v, x⟫_ℝ = 0 := Iff.rfl

/-- Subtract the component parallel to v. The division is used at v ≠ 0 in
the projection, Gaussian, and layer identities below. -/
noncomputable def transverse (v : E) : E →ₗ[ℝ] E where
  toFun x := x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v
  map_add' x y := by
    rw [inner_add_right, add_div, add_smul]
    abel
  map_smul' c x := by
    simp only [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul, mul_div_assoc]

theorem transverse_apply (v x : E) :
    transverse v x = x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v := rfl

theorem transverse_mem_normalPlane {v : E} (nonzero : v ≠ 0) (x : E) :
    transverse v x ∈ normalPlane v := by
  rw [mem_normalPlane, transverse_apply, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr nonzero)),
    sub_self]

theorem transverse_fixes_plane {v x : E} (perp : x ∈ normalPlane v) :
    transverse v x = x := by
  rw [transverse_apply, mem_normalPlane.mp perp, zero_div, zero_smul, sub_zero]

theorem transverse_self {v : E} (nonzero : v ≠ 0) : transverse v v = 0 := by
  rw [transverse_apply, real_inner_self_eq_norm_sq,
    div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr nonzero)), one_smul, sub_self]

theorem transverse_sub_smul {v : E} (nonzero : v ≠ 0) (x : E) (τ : ℝ) :
    transverse v (x - τ • v) = transverse v x := by
  rw [map_sub, map_smul, transverse_self nonzero, smul_zero, sub_zero]

theorem pair_transverse_right {v y : E} (perp : y ∈ normalPlane v) (x : E) :
    ⟪y, transverse v x⟫_ℝ = ⟪y, x⟫_ℝ := by
  rw [transverse_apply, inner_sub_right, real_inner_smul_right,
    real_inner_comm v y, mem_normalPlane.mp perp, mul_zero, sub_zero]

-- PROOF.md §2.2, (9): the longitudinal coordinate is signed and the
-- transverse coordinate does not change along the line being integrated.
/-- The exact Pythagorean split at the translated point in the winding integral. -/
theorem norm_sq_split {v : E} (nonzero : v ≠ 0) (x : E) (τ : ℝ) :
    ‖x - τ • v‖ ^ 2 =
      ‖transverse v x‖ ^ 2 + (⟪v, x⟫_ℝ / ‖v‖ - τ * ‖v‖) ^ 2 := by
  let c : ℝ := ⟪v, x⟫_ℝ / ‖v‖ ^ 2
  have split : x - τ • v = transverse v x + (c - τ) • v := by
    change x - τ • v = (x - c • v) + (c - τ) • v
    rw [sub_smul]
    abel
  have orthogonal : ⟪transverse v x, v⟫_ℝ = 0 :=
    (real_inner_comm v (transverse v x)).trans
      (mem_normalPlane.mp (transverse_mem_normalPlane nonzero x))
  have normalDistance : (c - τ) * ‖v‖ = ⟪v, x⟫_ℝ / ‖v‖ - τ * ‖v‖ := by
    dsimp only [c]
    field_simp [norm_ne_zero_iff.mpr nonzero]
  rw [split, norm_add_sq_real, real_inner_smul_right, orthogonal, mul_zero, mul_zero,
    add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_pow, normalDistance]

/-- Factor the individual Gaussian summand before periodizing and integrating
along v. In R189 the precision is π / s² for a positive radius s. -/
theorem gaussian_factor {v : E} (nonzero : v ≠ 0) (x : E) (τ precision : ℝ) :
    Real.exp (-precision * ‖x - τ • v‖ ^ 2) =
      Real.exp (-precision * ‖transverse v x‖ ^ 2) *
      Real.exp (-precision * (⟪v, x⟫_ℝ / ‖v‖ - τ * ‖v‖) ^ 2) := by
  rw [norm_sq_split nonzero, ← Real.exp_add]
  congr 1
  ring

/-- The ambient integral dual, reusing Mathlib's dual submodule for a bilinear form. -/
noncomputable abbrev integralDual (L : Submodule ℤ E) : Submodule ℤ E :=
  BilinForm.dualSubmodule (innerₗ E) L

theorem mem_integralDual {L : Submodule ℤ E} {y : E} :
    y ∈ integralDual L ↔ ∀ x ∈ L, ∃ m : ℤ, (m : ℝ) = ⟪y, x⟫_ℝ := by
  simp only [integralDual, BilinForm.mem_dualSubmodule, innerₗ_apply_apply, Submodule.mem_one]
  rfl

/-- Lattice projection, recorded as an image of ℤ-submodules of the same ambient space. -/
noncomputable def project (v : E) (L : Submodule ℤ E) : Submodule ℤ E :=
  L.map ((transverse v).restrictScalars ℤ)

theorem mem_project {v y : E} {L : Submodule ℤ E} :
    y ∈ project v L ↔ ∃ x ∈ L, transverse v x = y := Submodule.mem_map

-- PROOF.md §3, first step; also §2 immediately after (7).
/-- Taking the dual of the projected lattice *in the perpendicular plane*
is the same as restricting the original dual to that plane. -/
theorem dual_project (v : E) (L : Submodule ℤ E) :
    integralDual (project v L) ⊓ normalPlane v = integralDual L ⊓ normalPlane v := by
  ext y
  simp only [Submodule.mem_inf, mem_integralDual]
  constructor
  · intro ⟨paired, perp⟩
    refine ⟨fun x hx => ?_, perp⟩
    obtain ⟨m, hm⟩ := paired (transverse v x) (mem_project.mpr ⟨x, hx, rfl⟩)
    exact ⟨m, hm.trans (pair_transverse_right perp x)⟩
  · intro ⟨paired, perp⟩
    refine ⟨fun q hq => ?_, perp⟩
    obtain ⟨x, hx, rfl⟩ := mem_project.mp hq
    obtain ⟨m, hm⟩ := paired x hx
    exact ⟨m, hm.trans (pair_transverse_right perp x).symm⟩

/-- All signed longitudinal coordinates of a primitive integral normal are
integer multiples of its reciprocal length. The point with value one is an
explicit input; it is not inferred just from the dual membership. -/
theorem primitive_layer_coordinates {L : Submodule ℤ E} {w anchor : E}
    (integralNormal : w ∈ integralDual L) (anchorMem : anchor ∈ L)
    (valueOne : ⟪w, anchor⟫_ℝ = 1) :
    {a : ℝ | ∃ x ∈ L, ⟪w, x⟫_ℝ / ‖w‖ = a} =
      Set.range (fun m : ℤ => (m : ℝ) / ‖w‖) := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨m, hm⟩ := mem_integralDual.mp integralNormal x hx
    exact ⟨m, congrArg (· / ‖w‖) hm⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m • anchor, L.smul_mem m anchorMem, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, valueOne, mul_one]

/-- Subtract the integral value at the normal times a value-one point to
move a lattice point into the perpendicular slice. -/
theorem subtract_to_primitive_slice {L : Submodule ℤ E} {w anchor x : E}
    (integralNormal : w ∈ integralDual L) (anchorMem : anchor ∈ L)
    (valueOne : ⟪w, anchor⟫_ℝ = 1) (hx : x ∈ L) :
    ∃ m : ℤ, (m : ℝ) = ⟪w, x⟫_ℝ ∧ x - (m : ℝ) • anchor ∈ L ⊓ normalPlane w := by
  obtain ⟨m, hm⟩ := mem_integralDual.mp integralNormal x hx
  refine ⟨m, hm, Submodule.mem_inf.mpr ⟨?_, ?_⟩⟩
  · rw [Int.cast_smul_eq_zsmul ℝ]
    exact L.sub_mem hx (L.smul_mem m anchorMem)
  · change ⟪w, x - (m : ℝ) • anchor⟫_ℝ = 0
    rw [inner_sub_right, real_inner_smul_right, valueOne, ← hm, mul_one, sub_self]

-- PROOF.md §3, second step; SMALL-PEELS.md §2.2.
/-- A dual of the slice extends to the original lattice when an integral normal
has a value-one point. Subtracting its value at that point times the normal
is the extension. No general lattice biduality theorem is needed. -/
theorem dual_primitive_slice {L : Submodule ℤ E} {w anchor : E}
    (integralNormal : w ∈ integralDual L) (anchorMem : anchor ∈ L)
    (valueOne : ⟪w, anchor⟫_ℝ = 1) :
    integralDual (L ⊓ normalPlane w) ⊓ normalPlane w = project w (integralDual L) := by
  have nonzero : w ≠ 0 := by
    intro equality
    simp [equality] at valueOne
  ext y
  constructor
  · intro hy
    obtain ⟨paired, perp⟩ := Submodule.mem_inf.mp hy
    let extended := y - ⟪y, anchor⟫_ℝ • w
    have extendsIntegrally : extended ∈ integralDual L := by
      refine mem_integralDual.mpr fun x hx => ?_
      obtain ⟨m, hm, within⟩ := subtract_to_primitive_slice integralNormal anchorMem valueOne hx
      obtain ⟨k, hk⟩ := mem_integralDual.mp paired _ within
      refine ⟨k, hk.trans ?_⟩
      change ⟪y, x - (m : ℝ) • anchor⟫_ℝ = ⟪y - ⟪y, anchor⟫_ℝ • w, x⟫_ℝ
      rw [inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left, ← hm]
      ring
    refine mem_project.mpr ⟨extended, extendsIntegrally, ?_⟩
    change transverse w (y - ⟪y, anchor⟫_ℝ • w) = y
    rw [transverse_sub_smul nonzero, transverse_fixes_plane perp]
  · intro hy
    obtain ⟨extended, extendsIntegrally, rfl⟩ := mem_project.mp hy
    refine Submodule.mem_inf.mpr ⟨?_, transverse_mem_normalPlane nonzero _⟩
    refine mem_integralDual.mpr fun x hx => ?_
    obtain ⟨inL, perp⟩ := Submodule.mem_inf.mp hx
    obtain ⟨m, hm⟩ := mem_integralDual.mp extendsIntegrally x inL
    exact ⟨m, hm.trans (by
      rw [real_inner_comm x (transverse w extended), pair_transverse_right perp,
        real_inner_comm x extended])⟩

-- PROOF.md §2.2, (11), lines 182–204: the real quadratic-form calculation.
-- The integral two-column reindexing and the translated-Gaussian bound are separate.
private theorem norm_sq_lin_comb (a b : ℝ) (y z : E) :
    ‖a • y + b • z‖ ^ 2 =
      a ^ 2 * ‖y‖ ^ 2 + 2 * a * b * ⟪y, z⟫_ℝ + b ^ 2 * ‖z‖ ^ 2 := by
  simp only [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Two-column completion of squares: the remaining coefficient is the
square of the determinant divided by the first diagonal coefficient. -/
theorem two_column_completion {a b c d : ℝ} (nonzero : a ^ 2 + c ^ 2 ≠ 0) (y z : E) :
    ‖a • y + b • z‖ ^ 2 + ‖c • y + d • z‖ ^ 2 =
      (a ^ 2 + c ^ 2) * ‖y + ((a * b + c * d) / (a ^ 2 + c ^ 2)) • z‖ ^ 2 +
        (a * d - b * c) ^ 2 / (a ^ 2 + c ^ 2) * ‖z‖ ^ 2 := by
  let mix : ℝ := (a * b + c * d) / (a ^ 2 + c ^ 2)
  have last : ‖y + mix • z‖ ^ 2 = ‖y‖ ^ 2 + 2 * mix * ⟪y, z⟫_ℝ + mix ^ 2 * ‖z‖ ^ 2 := by
    simpa only [one_smul, one_pow, one_mul, mul_one] using norm_sq_lin_comb (1 : ℝ) mix y z
  change _ = (a ^ 2 + c ^ 2) * ‖y + mix • z‖ ^ 2 + _ * ‖z‖ ^ 2
  rw [norm_sq_lin_comb a b, norm_sq_lin_comb c d, last]
  dsimp only [mix]
  field_simp [nonzero]
  ring

private theorem scale_column_norm_sq (a b t : ℝ) (y z : E) :
    ‖(a / t) • y + (b / t) • z‖ ^ 2 = ‖a • y + b • z‖ ^ 2 / t ^ 2 := by
  have columnScale : (a / t) • y + (b / t) • z = t⁻¹ • (a • y + b • z) := by
    simp only [smul_add, smul_smul, div_eq_mul_inv]
    rw [mul_comm a, mul_comm b]
  rw [columnScale, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, div_eq_mul_inv]
  ring

/-- The equality underlying (11), with the determinant-one complement supplied.
The coefficient of ‖z‖² is exactly `1 / (s² X²)`. This theorem does not
sum over the lattice or assert (11)'s bound. -/
theorem winding_quadratic_completion {B s q p q' p' τ : ℝ}
    (Bpos : 0 < B) (spos : 0 < s) (detOne : q * p' - p * q' = 1) :
    let X2 := q ^ 2 + (B / s) ^ 2 * (p - τ * q) ^ 2
    ∃ mix : ℝ, ∀ y z : E,
      ‖q • y + q' • z‖ ^ 2 / B ^ 2 +
        ‖(p • y + p' • z) - τ • (q • y + q' • z)‖ ^ 2 / s ^ 2 =
        X2 / B ^ 2 * ‖y + mix • z‖ ^ 2 + 1 / (s ^ 2 * X2) * ‖z‖ ^ 2 := by
  intro X2
  let a := q / B
  let b := q' / B
  let c := (p - τ * q) / s
  let d := (p' - τ * q') / s
  have hB := ne_of_gt Bpos
  have hs := ne_of_gt spos
  have determinant : a * d - b * c = (B * s)⁻¹ := by
    calc
      _ = (q * p' - p * q') / (B * s) := by
        dsimp only [a, b, c, d]
        field_simp [hB, hs]
        ring
      _ = _ := by rw [detOne, one_div]
  have diagonalNonzero : a ^ 2 + c ^ 2 ≠ 0 := by
    intro equality
    obtain ⟨ha2, hc2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg c)).mp equality
    have ha : a = 0 := by
      by_contra h
      exact pow_ne_zero 2 h ha2
    have hc : c = 0 := by
      by_contra h
      exact pow_ne_zero 2 h hc2
    rw [ha, hc, zero_mul, mul_zero, sub_zero] at determinant
    exact inv_ne_zero (mul_ne_zero hB hs) determinant.symm
  have diagonal : a ^ 2 + c ^ 2 = X2 / B ^ 2 := by
    dsimp only [a, c, X2]
    field_simp [hB, hs]
  have X2Nonzero : X2 ≠ 0 := by
    intro equality
    rw [equality, zero_div] at diagonal
    exact diagonalNonzero diagonal
  have remainder : (a * d - b * c) ^ 2 / (a ^ 2 + c ^ 2) = 1 / (s ^ 2 * X2) := by
    rw [determinant, diagonal, inv_pow]
    field_simp [hB, hs, X2Nonzero]
  refine ⟨(a * b + c * d) / (a ^ 2 + c ^ 2), fun y z => ?_⟩
  have secondColumn :
      (p • y + p' • z) - τ • (q • y + q' • z) = (p - τ * q) • y + (p' - τ * q') • z := by
    simp only [smul_add, smul_smul, sub_smul]
    abel
  rw [secondColumn, ← scale_column_norm_sq, ← scale_column_norm_sq]
  change ‖a • y + b • z‖ ^ 2 + ‖c • y + d • z‖ ^ 2 = _
  rw [two_column_completion diagonalNonzero, remainder]
  congr 1
  congr 1

end KiwiLean.R189.MatchedProjection
