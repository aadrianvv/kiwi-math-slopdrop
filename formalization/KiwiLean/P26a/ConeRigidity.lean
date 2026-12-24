module

public import KiwiLean.P26a.GenericRigidity

public section

/-!
# Rigidity of a cone

Place the apex at the origin and use the affine hyperplane with first
coordinate one for the original graph. The original translations become
the off-diagonal blocks of a larger skew matrix.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.RigidityMatrix

open Koszul

variable {V L : Type*} [Field L] [CharZero L] {m : ℕ} {E : V → V → Prop}

@[expose] def cone (E : V → V → Prop) : Option V → Option V → Prop
  | none, none => False
  | some v, some w => E v w
  | _, _ => True

@[expose] def liftPoints (p : V → Fin m → L) : Option V → Fin (m + 1) → L
  | none => 0
  | some v => prepend 1 (p v)

private theorem skew_zero (S : Fin m → Fin m → L) (skew : ∀ i j, S i j = -S j i)
    (x : Fin m → L) : ∑ i, x i * dotProduct (S i) x = 0 := by
  simp only [dotProduct, Finset.mul_sum]
  apply (mul_eq_zero.mp (show (2 : L) * _ = 0 from ?_)).resolve_left two_ne_zero
  rw [two_mul, add_eq_zero_iff_eq_neg]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [skew i j]
  ring

theorem rigid_cone {p : V → Fin m → L} (h : Rigid E p) :
    Rigid (cone E) (liftPoints p) := by
  intro u hu
  let t (v : V) (i : Fin m) := (u (some v) - u none) i.succ
  have move : Motion E p t := by
    intro v w edge
    have eq := hu (some v) (some w) edge
    rw [dotProduct, Fin.sum_univ_succ] at eq
    simpa only [liftPoints, Pi.sub_apply, prepend_zero, prepend_succ, sub_self, zero_mul,
      zero_add, t, sub_sub_sub_cancel_right, dotProduct] using eq
  obtain ⟨b, S, skew, dec⟩ := h t move
  let M := prepend (prepend 0 (-b)) (fun i => prepend (b i) (S i))
  refine ⟨u none, M, ?_, ?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [M]
    exact skew _ _
  · intro v i
    cases v with
    | none => rw [liftPoints, dotProduct_zero, add_zero]
    | some v =>
      rw [← sub_eq_iff_eq_add', liftPoints, dotProduct, Fin.sum_univ_succ]
      cases i using Fin.cases with
      | zero =>
        have eq := hu (some v) none trivial
        rw [liftPoints, liftPoints, sub_zero, dotProduct, Fin.sum_univ_succ,
          prepend_zero, one_mul] at eq
        have htail : ∑ i, p v i * t v i = ∑ i, b i * p v i := by
          simp only [dec, mul_add, Finset.sum_add_distrib, skew_zero S skew (p v), add_zero]
          exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
        simp only [prepend_succ] at eq
        change u (some v) 0 - u none 0 + ∑ i, p v i * t v i = 0 at eq
        rw [htail, add_eq_zero_iff_eq_neg] at eq
        simp only [M, prepend_zero, prepend_succ, Pi.neg_apply, zero_mul, zero_add, neg_mul,
          Finset.sum_neg_distrib]
        exact eq
      | succ i =>
        simp only [M, prepend_zero, prepend_succ, mul_one]
        exact dec v i

@[expose] def Generic (q : V → Fin m → ℝ) : Prop :=
  AlgebraicIndependent ℚ (fun e : V × Fin m => q e.1 e.2)

@[expose] def GenericallyRigid (E : V → V → Prop) (m : ℕ) : Prop :=
  ∀ q : V → Fin m → ℝ, Generic q → Rigid E q

theorem Generic.restrict {W : Type*} {k : ℕ} {q : V → Fin m → ℝ} (h : Generic q)
    (f : W → V) (hf : Function.Injective f) (g : Fin k → Fin m) (hg : Function.Injective g) :
    Generic (fun w i => q (f w) (g i)) :=
  AlgebraicIndependent.comp h (Prod.map f g) (hf.prodMap hg)

theorem GenericallyRigid.cone_rigid [Fintype V] (h : GenericallyRigid E m) :
    GenericallyRigid (cone E) (m + 1) := by
  intro q hq
  have hg := hq.restrict some (Option.some_injective V) Fin.succ (Fin.succ_injective m)
  exact generic_of_rigid (rigid_cone (h _ hg)) q hq

#print axioms rigid_cone
#print axioms GenericallyRigid.cone_rigid

end KiwiLean.P26a.RigidityMatrix
