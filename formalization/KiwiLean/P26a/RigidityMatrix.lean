module

public import KiwiLean.P26a.Koszul

public section

/-!
# From linear syzygies to the rigidity matrix

The degree-two coordinates for a face ring are indexed by the squares
and the edges. We use both orders for each edge, and twice the usual
coefficient for a square. Dehomogenizing with respect to the last generic
parameter gives the rigidity equations directly.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.RigidityMatrix

open Koszul GradedPencil PencilBridge

variable {V L : Type*} [Field L] {m : ℕ}

/-- An infinitesimal motion preserves the edge lengths to first order. -/
@[expose] def Motion (E : V → V → Prop) (p u : V → Fin m → L) : Prop :=
  ∀ v w, E v w → dotProduct (p v - p w) (u v - u w) = 0

/-- All infinitesimal motions are translations plus skew linear maps. -/
@[expose] def Rigid (E : V → V → Prop) (p : V → Fin m → L) : Prop :=
  ∀ u, Motion E p u → ∃ (b : Fin m → L) (S : Fin m → Fin m → L),
    (∀ i j, S i j = -S j i) ∧ ∀ v i, u v i = b i + dotProduct (S i) (p v)

abbrev Slots (E : V → V → Prop) := {e : V × V // e.1 = e.2 ∨ E e.1 e.2}

variable (L) (E : V → V → Prop)

/-- The polarized degree-two product of the linear forms. -/
@[expose] def product : (V → L) →ₗ[L] (V → L) →ₗ[L] (Slots E → L) :=
  LinearMap.mk₂ L (fun a b e => a e.val.1 * b e.val.2 + a e.val.2 * b e.val.1)
    (fun a b c => by funext e; simp only [Pi.add_apply]; ring)
    (fun a b c => by funext e; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun a b c => by funext e; simp only [Pi.add_apply]; ring)
    (fun a b c => by funext e; simp only [Pi.smul_apply, smul_eq_mul]; ring)

variable {L E}

theorem product_comm (a b : V → L) : product L E a b = product L E b a := by
  funext e
  change a e.val.1 * b e.val.2 + a e.val.2 * b e.val.1 =
    b e.val.1 * a e.val.2 + b e.val.2 * a e.val.1
  ring

/-- Divide every column of the linear forms by its leading coefficient. -/
@[expose] def points (h : V → L) (f : Fin m → V → L) (v : V) (i : Fin m) :=
  f i v / h v

variable {h : V → L} {f : Fin m → V → L} (nz : ∀ v, h v ≠ 0)

include nz in
theorem recover (v : V) (i : Fin m) : h v * points h f v i = f i v :=
  mul_div_cancel₀ _ (nz v)

/-- Homogeneous multipliers for a velocity field. -/
@[expose] def coefficients (h : V → L) (f : Fin m → V → L) (u : V → Fin m → L) :
    Fin (m + 1) → V → L :=
  prepend (fun v => -(h v * dotProduct (points h f v) (u v))) (fun i v => h v * u v i)

include nz in
theorem rigidity_equation (u : V → Fin m → L) (e : Slots E) :
    (∑ i, product L E (prepend h f i) (coefficients h f u i)) e =
    -(h e.val.1 * h e.val.2) * dotProduct (points h f e.val.1 - points h f e.val.2)
      (u e.val.1 - u e.val.2) := by
  obtain ⟨⟨v, w⟩, he⟩ := e
  let p := points h f
  have sum : ∑ i, (f i v * (h w * u w i) + f i w * (h v * u v i)) =
      h v * h w * (dotProduct (p v) (u w) + dotProduct (p w) (u v)) := by
    rw [mul_add, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change _ = _ * (points h f v i * _) + _ * (points h f w i * _)
    rw [← recover (f := f) nz v i, ← recover (f := f) nz w i]
    ring
  rw [Fin.sum_univ_succ, Pi.add_apply, Finset.sum_apply]
  simp only [coefficients, prepend_zero, prepend_succ]
  change h v * -(h w * dotProduct (p w) (u w)) + h w * -(h v * dotProduct (p v) (u v)) +
      (∑ i, (f i v * (h w * u w i) + f i w * (h v * u v i))) =
    -(h v * h w) * dotProduct (p v - p w) (u v - u w)
  rw [sum, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  ring

include nz in
theorem rigid_of_koszul (hk : OnlyKoszul (product L E) (prepend h f)) :
    Rigid E (points h f) := by
  intro u hu
  have hrel : ∑ i, product L E (prepend h f i) (coefficients h f u i) = 0 := by
    funext e
    rw [rigidity_equation nz]
    obtain ⟨⟨v, w⟩, he⟩ := e
    change -(h v * h w) * dotProduct (points h f v - points h f w) (u v - u w) = 0
    change v = w ∨ E v w at he
    rcases he with rfl | edge
    · rw [sub_self, zero_dotProduct, mul_zero]
    · rw [hu v w edge, mul_zero]
  obtain ⟨S, skew, dec⟩ := hk _ hrel
  refine ⟨fun i => S i.succ 0, fun i j => S i.succ j.succ, fun i j => skew _ _, ?_⟩
  intro v i
  have eq := congrFun (dec i.succ) v
  rw [Fin.sum_univ_succ, Pi.add_apply, Finset.sum_apply] at eq
  simp only [coefficients, prepend_succ, prepend_zero, Pi.smul_apply, smul_eq_mul] at eq
  apply mul_left_cancel₀ (nz v)
  rw [eq, mul_add, mul_comm (h v), dotProduct, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm (h v), recover nz]

variable {F R n T : Type*} [CommRing R] [Algebra L R] {P : Pieces L R}
    [FiniteDimensional L P.R] [FiniteDimensional L P.S] {B : Based n T P}
    (H : B.Socle) [FiniteDimensional L R] [Fintype n] [Fintype T]
    [DecidableEq n] [DecidableEq T] [Nonempty n] [CharZero L]
    [Field F] [Algebra F L] [Algebra (MvPolynomial (T ⊕ T) F) L]
    [IsFractionRing (MvPolynomial (T ⊕ T) F) L] [IsScalarTower F (MvPolynomial (T ⊕ T) F) L]

include H nz in
/-- The six-dimensional conclusion with explicit face-ring hypotheses.
The five parameters and the two additional forms give seven homogeneous
coordinates before division by the leading row h. -/
theorem six_rigid {θ : Fin 5 → V → L}
    (C : Reduction P (product L E) θ) (reg : LinearRegular (product L E) 5 θ)
    (x : V → L) (hx : C.q x = P.ell) (g : B.Generic F (C.q h)) :
    Rigid E (points h (prepend x θ)) :=
  rigid_of_koszul nz (C.onlyKoszul product_comm H reg x h hx g)

#print axioms rigidity_equation
#print axioms rigid_of_koszul
#print axioms six_rigid

end KiwiLean.P26a.RigidityMatrix
