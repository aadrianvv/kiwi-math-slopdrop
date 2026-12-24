module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Derivation.Basic

public section

/-!
# Differentiating a spectral projector without fixing its eigenspaces

This is the matrix calculation behind equation (4) of P26a.  We differentiate
the identities `P²=P` and `Y P=P Y` in fixed ambient coordinates, then test
on eigenvectors at the given point.  In particular the bilinear form and the
test eigenvectors need not be constant under the derivation. No simplicity
of any eigenvalue, nor disjoint spectra on an ambient complement, are used.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.ProjectorJet

variable {F K n : Type*} [Field F] [Field K] [Algebra F K] [Fintype n]

/-- Matrix differentiation in a fixed basis over a differential field. -/
@[expose] def diff (d : Derivation F K K) (A : Matrix n n K) : Matrix n n K :=
  fun i j => d (A i j)

theorem product_rule (d : Derivation F K K) (A C : Matrix n n K) :
    diff d (A * C) = diff d A * C + A * diff d C := by
  ext i j
  simp only [diff, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

/-- Pairing with two test eigenvectors proves the primary-block calculation:
within a common eigenspace use differentiated idempotency; across two
different eigenspaces use differentiated commutation. -/
theorem derivative_pair_zero (d : Derivation F K K) (P Y : Matrix n n K)
    (idempotent : P * P = P) (commutes : Y * P = P * Y)
    (B : LinearMap.BilinForm K (n → K))
    (pSelf : ∀ a b, B (P.mulVecLin a) b = B a (P.mulVecLin b))
    (ySelf : ∀ a b, B (Y.mulVecLin a) b = B a (Y.mulVecLin b))
    (v w : n → K) (p q mu nu : K)
    (hpv : P.mulVecLin v = p • v) (hpw : P.mulVecLin w = q • w)
    (hyv : Y.mulVecLin v = mu • v) (hyw : Y.mulVecLin w = nu • w)
    (hprojector : p = 0 ∨ p = 1)
    (same : mu = nu → p = q)
    (off : mu ≠ nu → B ((diff d Y).mulVecLin v) w = 0) :
    B ((diff d P).mulVecLin v) w = 0 := by
  have hid := congrArg (diff d) idempotent
  rw [product_rule] at hid
  have hcomm := congrArg (diff d) commutes
  rw [product_rule, product_rule] at hcomm
  have his := congrArg (fun A : Matrix n n K => B (A.mulVecLin v) w) hid
  have hcs := congrArg (fun A : Matrix n n K => B (A.mulVecLin v) w) hcomm
  simp only [Matrix.mulVecLin_mul, LinearMap.add_apply,
    LinearMap.comp_apply, map_add, hpv, map_smul, LinearMap.smul_apply, pSelf, hpw,
    smul_eq_mul] at his
  by_cases heq : p = q
  · subst q
    rcases hprojector with rfl | rfl
    · simpa using his.symm
    · simpa using his
  · have hmn : mu ≠ nu := fun h => heq (same h)
    simp only [Matrix.mulVecLin_mul, LinearMap.add_apply,
      LinearMap.comp_apply, map_add, hpv, hyv, map_smul, LinearMap.smul_apply,
      ySelf, hyw, pSelf, hpw, smul_eq_mul, off hmn, mul_zero, zero_add, add_zero] at hcs
    have hz : (nu - mu) * B ((diff d P).mulVecLin v) w = 0 := by
      rw [sub_mul, sub_eq_zero]
      exact hcs
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hmn.symm)

/-- The complete zero compression on the span: the input vectors need not
be a basis and may cover only the moving space, not the ambient space. -/
theorem derivative_zero_on_span {ι : Type*} (d : Derivation F K K) (P Y : Matrix n n K)
    (idempotent : P * P = P) (commutes : Y * P = P * Y)
    (B : LinearMap.BilinForm K (n → K))
    (pSelf : ∀ a b, B (P.mulVecLin a) b = B a (P.mulVecLin b))
    (ySelf : ∀ a b, B (Y.mulVecLin a) b = B a (Y.mulVecLin b))
    (v : ι → n → K) (p e : ι → K)
    (hp : ∀ i, P.mulVecLin (v i) = p i • v i)
    (he : ∀ i, Y.mulVecLin (v i) = e i • v i)
    (hprojector : ∀ i, p i = 0 ∨ p i = 1)
    (same : ∀ i j, e i = e j → p i = p j)
    (off : ∀ i j, e i ≠ e j → B ((diff d Y).mulVecLin (v i)) (v j) = 0)
    {a b : n → K} (ha : a ∈ Submodule.span K (Set.range v))
    (hb : b ∈ Submodule.span K (Set.range v)) :
    B ((diff d P).mulVecLin a) b = 0 := by
  have hz (i j : ι) : B ((diff d P).mulVecLin (v i)) (v j) = 0 :=
    derivative_pair_zero d P Y idempotent commutes B pSelf ySelf (v i) (v j)
      (p i) (p j) (e i) (e j) (hp i) (hp j) (he i) (he j) (hprojector i)
      (same i j) (off i j)
  have hz' (i : ι) : B ((diff d P).mulVecLin (v i)) b = 0 := by
    have hle : Submodule.span K (Set.range v) ≤
        LinearMap.ker (B ((diff d P).mulVecLin (v i))) :=
      Submodule.span_le.mpr (fun x ⟨j, hj⟩ => hj ▸ hz i j)
    exact hle hb
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hz' i
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, zero_add]
  | smul c x _ hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_zero]

/-- Differentiating `L Y = X` gives the derivative of a multiplier
`Y = L⁻¹X`. Only injectivity of left multiplication by L is used.
The terms U and V are the normalized derivatives of X and L. -/
theorem derivative_of_multiplier (d : Derivation F K K) (L X Y U V : Matrix n n K)
    (injective : Function.Injective (fun Z : Matrix n n K => L * Z))
    (hLY : L * Y = X) (hU : L * U = diff d X) (hV : L * V = diff d L) :
    diff d Y = U - V * Y := by
  have h := congrArg (diff d) hLY
  rw [product_rule, ← hU, ← hV, mul_assoc] at h
  have sum : V * Y + diff d Y = U := by
    apply injective
    change L * (V * Y + diff d Y) = L * U
    rwa [mul_add]
  exact eq_sub_of_add_eq ((add_comm _ _).trans sum)

/-- The noncommuting correction term `V * Y` does not destroy off-diagonal
orthogonality on eigenspaces of Y. This gives the precise hypothesis required
by `derivative_zero_on_span` from the orthogonality of ordinary multipliers
U and V as in P26a equation (3). -/
theorem derivative_cross_of_multiplier
    (d : Derivation F K K) (L X Y U V : Matrix n n K)
    (injective : Function.Injective (fun Z : Matrix n n K => L * Z))
    (hLY : L * Y = X) (hU : L * U = diff d X) (hV : L * V = diff d L)
    (B : LinearMap.BilinForm K (n → K)) (u w : n → K) (mu : K)
    (hu : Y.mulVecLin u = mu • u)
    (hU₀ : B (U.mulVecLin u) w = 0) (hV₀ : B (V.mulVecLin u) w = 0) :
    B ((diff d Y).mulVecLin u) w = 0 := by
  rw [derivative_of_multiplier d L X Y U V injective hLY hU hV]
  have sub : (U - V * Y).mulVecLin u = U.mulVecLin u - (V * Y).mulVecLin u :=
    Matrix.sub_mulVec _ _ _
  rw [sub, Matrix.mulVecLin_mul, LinearMap.comp_apply, hu]
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hU₀, hV₀,
    smul_zero, sub_zero]

end KiwiLean.P26a.ProjectorJet
