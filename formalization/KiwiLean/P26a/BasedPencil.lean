module

public import KiwiLean.P26a.Prolongation

public section

/-!
# The pencil in bases of the graded pieces

Start with actual products in the graded algebra. The pencil, including
its matrix identities and the constant coefficient tensor C, is constructed
in bases of the degree-one and degree-two pieces.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.PencilBridge

open GradedPencil Module

noncomputable section

variable {L R n T : Type*} [Field L] [CommRing R] [Algebra L R]
    [Fintype n] [Fintype T] [DecidableEq n] [DecidableEq T]
    {P : Pieces L R} [FiniteDimensional L P.R] [FiniteDimensional L P.S]

/-- Fixed bases and the middle-degree hypotheses over the function field. -/
structure Based (n T : Type*) (P : Pieces L R) [FiniteDimensional L P.R]
    [FiniteDimensional L P.S] where
  t : Basis T L P.T
  r : Basis n L P.R
  deg : R →ₗ[L] L
  an : Anisotropic P deg
  dim : finrank L P.R = finrank L P.S
  gen : Submodule.span L (Set.range (fun ij : T × T =>
    mul₁ P (t ij.1) (t ij.2))) = ⊤

namespace Based

variable (B : Based n T P)

@[expose] def lin : (T → L) →ₗ[L] (n → L) :=
  B.r.equivFun.toLinearMap.comp ((mul₁ P P.ell).comp B.t.equivFun.symm.toLinearMap)

@[expose] def times (i : T) : Matrix n T L := LinearMap.toMatrix B.t B.r (mul₁ P (B.t i))

@[expose] def mult (x : T → L) : Matrix n n L :=
  LinearMap.toMatrix B.r B.r (multiplier P B.deg B.an B.dim (B.t.equivFun.symm x))

@[expose] def gram : Matrix n n L := Matrix.of fun i j => pairing P B.deg (B.r i) (B.r j)

@[expose] def tensor (i j : n) (k : T) : L :=
  B.deg (((B.t k : R) * B.r j) * B.r i)

omit [DecidableEq n] [DecidableEq T] in
theorem lin_apply (x : P.T) :
    B.lin (B.t.equivFun x) = B.r.equivFun (mul₁ P P.ell x) := by
  simp only [lin, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

omit [DecidableEq n] in
theorem times_apply (i : T) (x : P.T) :
    (B.times i).mulVecLin (B.t.equivFun x) = B.r.equivFun (mul₁ P (B.t i) x) := by
  rw [times, Matrix.mulVecLin_apply, Basis.equivFun_apply, Basis.equivFun_apply]
  exact LinearMap.toMatrix_mulVec_repr _ _ _ _

omit [DecidableEq T] in
theorem mult_apply (x : P.T) (a : P.R) :
    (B.mult (B.t.equivFun x)).mulVecLin (B.r.equivFun a) =
      B.r.equivFun (multiplier P B.deg B.an B.dim x a) := by
  rw [mult, LinearEquiv.symm_apply_apply, Matrix.mulVecLin_apply, Basis.equivFun_apply,
    Basis.equivFun_apply]
  exact LinearMap.toMatrix_mulVec_repr _ _ _ _

omit [DecidableEq n] [DecidableEq T] [Fintype T] in
theorem gram_apply (i : n) (a : n → L) :
    dotProduct (B.gram i) a = pairing P B.deg (B.r i) (B.r.equivFun.symm a) := by
  rw [Basis.equivFun_symm_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

omit [DecidableEq n] [DecidableEq T] [Fintype T] in
theorem pair (a b : n → L) :
    pairing P B.deg (B.r.equivFun.symm a) (B.r.equivFun.symm b) =
      dotProduct a (B.gram.mulVecLin b) := by
  rw [Basis.equivFun_symm_apply, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← B.gram_apply]
  rfl

omit [DecidableEq n] [DecidableEq T] [Fintype T] in
theorem middle : Function.Injective B.gram.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro a ha
  have eq := B.pair a a
  rw [LinearMap.mem_ker.mp ha, dotProduct_zero] at eq
  apply B.r.equivFun.symm.injective
  rw [map_zero]
  exact pairing_zero B.an _ eq

omit [DecidableEq n] [DecidableEq T] [Fintype n] in
theorem tensor_eval (i j : n) (x : P.T) :
    dotProduct (B.tensor i j) (B.t.equivFun x) = B.deg (((x : R) * B.r j) * B.r i) := by
  conv_rhs => rw [← B.t.sum_equivFun x]
  rw [Submodule.coe_sum, Finset.sum_mul, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Submodule.coe_smul_of_tower, smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul,
    mul_comm]
  rfl

omit [DecidableEq T] in
theorem raw (x : T → L) (i j : n) :
    (B.gram * B.mult x) i j = dotProduct (B.tensor i j) x := by
  obtain ⟨u, rfl⟩ := B.t.equivFun.surjective x
  rw [mult, LinearEquiv.symm_apply_apply, Matrix.mul_apply, B.tensor_eval]
  simp only [LinearMap.toMatrix_apply]
  let a := multiplier P B.deg B.an B.dim u (B.r j)
  change dotProduct (B.gram i) (B.r.repr a) = _
  rw [← Basis.equivFun_apply, B.gram_apply, LinearEquiv.symm_apply_apply, pairing_symm,
    pairing_apply, show (P.ell : R) * a = (u : R) * B.r j from multiplier_spec _ _ _ _ _ _]

omit [DecidableEq n] in
theorem generated : Submodule.span L (Set.range (fun ij : T × T =>
    (B.times ij.1).mulVecLin (B.t.equivFun (B.t ij.2)))) = ⊤ := by
  have h := congrArg (Submodule.map B.r.equivFun.toLinearMap) B.gen
  rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range] at h
  simp only [B.times_apply]
  rw [← h, ← Set.range_comp]
  rfl

variable (y z : P.T) (incidence : ∃ w : P.T, (y : R) * z = (P.ell : R) * w)

/-- Multiplication pencil on the original function field. -/
@[expose] def pencil (incidence : ∃ w : P.T, (y : R) * z = (P.ell : R) * w) :
    Pencil L n T where
  ell := B.t.equivFun P.ell
  z := B.t.equivFun z
  y := B.t.equivFun y
  basis i := B.t.equivFun (B.t i)
  spanning := (B.t.map B.t.equivFun).span_eq
  L := B.lin
  X := B.times
  M := B.mult
  G := B.gram
  B := (pairing P B.deg).comp B.r.equivFun.symm.toLinearMap B.r.equivFun.symm.toLinearMap
  C := B.tensor
  symmetric i j := by
    funext k
    unfold tensor
    congr 1
    ac_rfl
  gram := B.pair
  middle := B.middle
  atEll i j := by
    rw [B.tensor_eval, gram, Matrix.of_apply, pairing_symm, pairing_apply]
  raw := B.raw
  product i x := by
    obtain ⟨u, rfl⟩ := B.t.equivFun.surjective x
    rw [B.times_apply, B.lin_apply, B.mult_apply, multiplier_on_linear]
    exact congrArg B.r.equivFun (Subtype.ext (by rw [mul₁_coe, mul₁_coe, mul_comm]))
  exchange x t := by
    obtain ⟨u, rfl⟩ := B.t.equivFun.surjective x
    obtain ⟨v, rfl⟩ := B.t.equivFun.surjective t
    rw [B.lin_apply, B.lin_apply, B.mult_apply, B.mult_apply, multiplier_on_linear,
      multiplier_on_linear]
    exact congrArg B.r.equivFun (Subtype.ext (by rw [mul₁_coe, mul₁_coe, mul_comm]))
  exchange₂ x t u := by
    obtain ⟨a, rfl⟩ := B.t.equivFun.surjective x
    obtain ⟨b, rfl⟩ := B.t.equivFun.surjective t
    obtain ⟨c, rfl⟩ := B.t.equivFun.surjective u
    simp only [B.lin_apply, B.mult_apply]
    rw [multipliers_exchange]
  generated := B.generated
  special := by
    obtain ⟨w, hw⟩ := incidence
    refine ⟨B.t.equivFun w, ?_⟩
    rw [B.lin_apply, B.lin_apply, B.mult_apply, multiplier_on_linear]
    exact congrArg B.r.equivFun (Subtype.ext (by rw [mul₁_coe, mul₁_coe, hw]))

@[expose] def coordinates :
    Coordinates P B.deg B.an B.dim y z (B.pencil y z incidence) where
  t := B.t.equivFun.toLinearMap
  r := B.r.equivFun.toLinearMap
  faithful := B.t.equivFun.injective
  span := by rw [LinearEquiv.coe_coe, Set.range_eq_univ.mpr B.t.equivFun.surjective,
    Submodule.span_univ]
  ell := rfl
  atY := rfl
  atZ := rfl
  atL := B.lin_apply
  pairing a b := by
    change pairing P B.deg (B.r.equivFun.symm (B.r.equivFun a))
      (B.r.equivFun.symm (B.r.equivFun b)) = pairing P B.deg a b
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  action := B.mult_apply

#print axioms pencil
#print axioms coordinates

end Based
end
end KiwiLean.P26a.PencilBridge
