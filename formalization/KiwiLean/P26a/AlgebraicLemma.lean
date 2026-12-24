module

public import KiwiLean.P26a.GenericDirections

public section

/-!
# The two-form lemma over the rational function field

Use bases of the first two graded pieces over the joint coefficient field
of ℓ and z. The hypotheses here concern the graded algebra, its constant
structure coefficients, the defining ideal and the socle trace. The proof
constructs the pencil, its two coordinate derivations, both prolongations
and the spectral projection over the required finite extension.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.PencilBridge.Based

noncomputable section

open GradedPencil MvPolynomial Module

variable {F L R n T : Type*} [Field L] [CommRing R] [Algebra L R]
    {P : Pieces L R} [FiniteDimensional L P.R] [FiniteDimensional L P.S]
    (B : Based n T P)

/-- Evaluation in the degree-one basis of the graded algebra. -/
@[expose] def evaluate : MvPolynomial T L →ₐ[L] R := aeval fun i => (B.t i : R)

/-- The subspace spanned by homogeneous products of degree d. -/
@[expose] def piece (d : ℕ) : Submodule L R :=
  (homogeneousSubmodule T L d).map B.evaluate.toLinearMap

theorem evaluate_X (i : T) : B.evaluate (X i) = (B.t i : R) := aeval_X _ _

theorem mem_piece {a : R} {d : ℕ} : a ∈ B.piece d ↔
    ∃ p : MvPolynomial T L, p.IsHomogeneous d ∧ B.evaluate p = a := by
  simp only [piece, Submodule.mem_map, mem_homogeneousSubmodule, AlgHom.toLinearMap_apply]

theorem piece_mul {a b : R} {d k : ℕ} (h : a ∈ B.piece d) (h' : b ∈ B.piece k) :
    a * b ∈ B.piece (d + k) := by
  obtain ⟨p, hp, rfl⟩ := B.mem_piece.mp h
  obtain ⟨q, hq, rfl⟩ := B.mem_piece.mp h'
  exact B.mem_piece.mpr ⟨p * q, hp.mul hq, map_mul _ _ _⟩

theorem mem_one (a : P.T) : (a : R) ∈ B.piece 1 := by
  have h : (⊤ : Submodule L P.T) ≤ (B.piece 1).comap P.T.subtype := by
    rw [← B.t.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact B.mem_piece.mpr ⟨X i, isHomogeneous_X _ _, B.evaluate_X _⟩
  exact h (show a ∈ ⊤ from Submodule.mem_top)

theorem mem_two (a : P.R) : (a : R) ∈ B.piece 2 := by
  have h : (⊤ : Submodule L P.R) ≤ (B.piece 2).comap P.R.subtype := by
    rw [← B.gen, Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change (mul₁ P (B.t i) (B.t j) : R) ∈ B.piece 2
    rw [mul₁_coe]
    exact B.piece_mul (B.mem_one _) (B.mem_one _)
  exact h (show a ∈ ⊤ from Submodule.mem_top)

/-- The low-degree presentation and the relevant Gorenstein conditions.
The socle trace is extended by zero on lower homogeneous degrees. -/
structure Socle : Prop where
  low : Prolongation.LowRelations B.evaluate
  zero : ∀ d ≤ 4, ∀ a ∈ B.piece d, B.deg a = 0
  top : ∀ a ∈ B.piece 5, B.deg a = 0 → a = 0
  separate : ∀ a : P.T, (∀ b ∈ B.piece 4, B.deg ((a : R) * b) = 0) → a = 0
  dim : finrank L P.T = finrank L (B.piece 4)

/-- The middle tests can be deduced from anisotropy alone. -/
theorem sep₂ (a b : P.R) (test : ∀ p : MvPolynomial T L, p.IsHomogeneous 3 →
    B.deg ((a : R) * B.evaluate p) = B.deg ((b : R) * B.evaluate p)) : a = b := by
  obtain ⟨p, hp, he⟩ := B.mem_piece.mp (B.piece_mul (B.mem_one P.ell) (B.mem_two (a - b)))
  apply sub_eq_zero.mp
  apply B.an
  rw [← he, mul_comm, Submodule.coe_sub, sub_mul, map_sub, test p hp, sub_self]

variable {B} (H : B.Socle)

include H in
theorem Socle.sep₁ (a b : P.T) (test : ∀ p : MvPolynomial T L, p.IsHomogeneous 4 →
    B.deg ((a : R) * B.evaluate p) = B.deg ((b : R) * B.evaluate p)) : a = b := by
  apply sub_eq_zero.mp
  apply H.separate
  intro u hu
  obtain ⟨p, hp, rfl⟩ := B.mem_piece.mp hu
  rw [Submodule.coe_sub, sub_mul, map_sub, test p hp, sub_self]

include H in
theorem Socle.dual₅ (w : R →ₗ[L] L) :
    ∃ c : L, ∀ a ∈ B.piece 5, w a = c * B.deg a := by
  by_cases h : ∃ q ∈ B.piece 5, B.deg q ≠ 0
  · obtain ⟨q, hq, hn⟩ := h
    refine ⟨w q / B.deg q, fun a ha => ?_⟩
    have eq : B.deg q • a - B.deg a • q = 0 := by
      apply H.top _ ((B.piece 5).sub_mem ((B.piece 5).smul_mem _ ha) ((B.piece 5).smul_mem _ hq))
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    have hw := congrArg w eq
    rw [map_sub, map_smul, map_smul, map_zero, sub_eq_zero, smul_eq_mul, smul_eq_mul] at hw
    rw [div_mul_eq_mul_div, eq_div_iff hn, mul_comm, hw, mul_comm]
  · refine ⟨0, fun a ha => ?_⟩
    have hz : B.deg a = 0 := Classical.byContradiction fun hn => h ⟨a, ha, hn⟩
    rw [H.top a ha hz, map_zero, zero_mul]

variable [FiniteDimensional L R]

set_option backward.isDefEq.respectTransparency.types false in
include H in
theorem Socle.dual₄ (w : R →ₗ[L] L) :
    ∃ a : P.T, ∀ b ∈ B.piece 4, w b = B.deg ((a : R) * b) := by
  let f : P.T →ₗ[L] Module.Dual L (B.piece 4) :=
    LinearMap.mk₂ L (fun (a : P.T) (b : B.piece 4) => B.deg ((a : R) * b))
      (fun a b c => by simp [add_mul]) (fun a b c => by simp)
      (fun a b c => by simp [mul_add]) (fun a b c => by simp)
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    apply H.separate
    intro b hb
    exact congrArg (fun g : Module.Dual L (B.piece 4) => g ⟨b, hb⟩) (LinearMap.mem_ker.mp ha)
  have dim : finrank L P.T = finrank L (Module.Dual L (B.piece 4)) := by
    rw [Subspace.dual_finrank_eq, H.dim]
  obtain ⟨a, he⟩ := (f.linearEquivOfInjective inj dim).surjective (w.domRestrict (B.piece 4))
  refine ⟨a, fun b hb => ?_⟩
  exact congrArg (fun g : Module.Dual L (B.piece 4) => g ⟨b, hb⟩) he.symm

variable [Fintype n] [Fintype T] [DecidableEq n] [DecidableEq T] {z : P.T}

/-- The quotient presentation used for both prolongations. -/
@[expose] def Socle.presentation (H : B.Socle) (y z : P.T)
    (incidence : ∃ w : P.T, (y : R) * z = (P.ell : R) * w) :
    Presentation R (B.pencil y z incidence) where
  φ := B.evaluate
  tr := B.deg
  v := P.T.subtype.comp B.t.equivFun.symm.toLinearMap
  r := P.R.subtype.comp B.r.equivFun.symm.toLinearMap
  variable_eq i := by
    change B.evaluate (X i) = (B.t.equivFun.symm (B.t.equivFun (B.t i)) : R)
    rw [LinearEquiv.symm_apply_apply, B.evaluate_X]
  product i u := by
    obtain ⟨a, rfl⟩ := B.t.equivFun.surjective u
    change B.evaluate (X i) * (B.t.equivFun.symm (B.t.equivFun a) : R) =
      (B.r.equivFun.symm ((B.times i).mulVecLin (B.t.equivFun a)) : R)
    rw [B.evaluate_X, B.times_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      mul₁_coe]
  normalized i a := by
    obtain ⟨u, rfl⟩ := B.r.equivFun.surjective a
    change B.evaluate (X i) * (B.r.equivFun.symm (B.r.equivFun u) : R) =
      (B.t.equivFun.symm (B.t.equivFun P.ell) : R) *
      (B.r.equivFun.symm ((B.mult (B.t.equivFun (B.t i))).mulVecLin (B.r.equivFun u)) : R)
    rw [B.evaluate_X, B.mult_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, multiplier_spec]
  low := H.low
  trace_zero p d hd hp := H.zero d hd _ (B.mem_piece.mpr ⟨p, hp, rfl⟩)
  sep₂ a b h := B.r.equivFun.symm.injective (B.sep₂ _ _ h)
  sep₁ a b h := B.t.equivFun.symm.injective (H.sep₁ _ _ h)
  dual₄ w := by
    obtain ⟨a, ha⟩ := H.dual₄ w
    refine ⟨B.t.equivFun a, fun p hp => ?_⟩
    change w (B.evaluate p) = B.deg ((B.t.equivFun.symm (B.t.equivFun a) : R) * B.evaluate p)
    rw [LinearEquiv.symm_apply_apply]
    exact ha _ (B.mem_piece.mpr ⟨p, hp, rfl⟩)
  dual₅ w := by
    obtain ⟨c, hc⟩ := H.dual₅ w
    exact ⟨c, fun p hp => hc _ (B.mem_piece.mpr ⟨p, hp, rfl⟩)⟩

variable [Field F] [Algebra F L] [Algebra (MvPolynomial (T ⊕ T) F) L]
    [IsFractionRing (MvPolynomial (T ⊕ T) F) L] [IsScalarTower F (MvPolynomial (T ⊕ T) F) L]
    [Nonempty n] [CharZero L] (g : B.Generic F z)

include g H in
theorem proportional (y : P.T) (h : ∃ w : P.T, (y : R) * z = (P.ell : R) * w) :
    ∃ c : L, y = c • P.ell := by
  let A := H.presentation y z h
  exact (B.coordinates y z h).two_form_over_ground (g.directions y h) A.first A.second

include g H in
/-- Equation (1) of the rigidity manuscript. -/
theorem algebraic_lemma :
    {y : P.T | ∃ w : P.T, (z : R) * y = (P.ell : R) * w} =
      (Submodule.span L {P.ell} : Set P.T) := by
  ext y
  rw [Set.mem_ofPred, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := proportional H g y (by simpa only [mul_comm (y : R)] using h)
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    refine ⟨c • z, ?_⟩
    rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, mul_smul_comm, mul_smul_comm,
      mul_comm]

#print axioms Socle.presentation
#print axioms proportional
#print axioms algebraic_lemma

end
end KiwiLean.P26a.PencilBridge.Based
