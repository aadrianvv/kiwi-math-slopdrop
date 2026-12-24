module

public import KiwiLean.R420.Parameters
public import KiwiLean.R420.ScalarTransfer
public import KiwiLean.R420.Stress
public import KiwiLean.P26a.ConeRigidity
public import KiwiLean.P26a.ExtendIdeal

/-! # Evaluation at algebraically independent real coordinates -/
public section
noncomputable section
namespace KiwiLean.R420
open MvPolynomial P26a.FaceRing P26a.Koszul
set_option autoImplicit false

variable {V : Type*} [Fintype V] {d m : ℕ}

theorem transfer (Δ : P26a.FaceRing.Complex V) (p : V → Fin d → ℝ)
    (g : P26a.RigidityMatrix.Generic p)
    (h : Detects (Δ.reduced (prepend 1 (parameters d V ℚ))) m) :
    Detects (Δ.reduced (augmented p)) m := by
  let v : Fin d × V → ℝ := fun e => p e.2 e.1
  let f := (aeval (R:=ℚ) v).toRingHom
  have inj : Function.Injective f :=
    AlgebraicIndependent.comp g Prod.swap (Equiv.prodComm _ _).injective
  let e : Functions d V ℚ →+* ℝ := IsFractionRing.lift inj
  let : Algebra (Functions d V ℚ) ℝ := e.toAlgebra
  have ev (i : Fin d) (x : V) :
      algebraMap (Functions d V ℚ) ℝ (parameters d V ℚ i x) = p x i := by
    change IsFractionRing.lift inj
      (algebraMap (MvPolynomial (Fin d × V) ℚ) (Functions d V ℚ) (X (i,x))) = _
    rw [IsFractionRing.lift_algebraMap]
    exact aeval_X v (i,x)
  have same : (fun i x => algebraMap (Functions d V ℚ) ℝ
      (prepend 1 (parameters d V ℚ) i x)) = augmented p := by
    funext i x
    cases i using Fin.cases with
    | zero => simp [augmented]
    | succ i => simp only [augmented,prepend_succ,ev]
  have lift := h.extend ℝ
  rw [P26a.Extension.reduced_map,same] at lift
  exact lift

#print axioms transfer
end KiwiLean.R420
