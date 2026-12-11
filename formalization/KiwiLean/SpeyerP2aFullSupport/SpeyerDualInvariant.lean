module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerDualGeometry
public import KiwiLean.SpeyerP2aFullSupport.SpeyerSumFactorization
public import KiwiLean.SpeyerP2aFullSupport.SpeyerF0DiagonalH

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped BigOperators Classical MonoidAlgebra Polynomial

theorem torusScalar_invert {n : ℕ} (T : Fin (n+1) → ℝˣ) :
    (torusScalar T).comp (MonoidAlgebra.mapDomainRingHom ℚ (invertRoot n)) =
      torusScalar (fun i => (T i)⁻¹) := by
  apply RingHom.ext
  intro u
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add,hv,hw]
  | single x a =>
    change torusScalar T (MonoidAlgebra.mapDomain (invertRoot n) (MonoidAlgebra.single x a)) = _
    rw [MonoidAlgebra.mapDomain_single]
    simp only [torusScalar,MonoidAlgebra.liftNCRingHom_single]
    change (algebraMap ℚ ℝ) a * (torusUnit T x⁻¹ : ℝ) =
      (algebraMap ℚ ℝ) a * (torusUnit (fun i => (T i)⁻¹) x : ℝ)
    congr 1
    apply congrArg (fun y : ℝˣ => (y:ℝ))
    change (∏ i, T i^(-x.toAdd.val i)) = ∏ i, ((T i)⁻¹)^(x.toAdd.val i)
    simp only [zpow_neg,inv_zpow]

theorem dual_hilbert {n : ℕ} (M : Matroid (Fin (n+1))) (hM : M.E=univ)
    {B : Set (Fin (n+1))} (hB : M.IsBase B)
    (T : Fin (n+1) → ℝˣ) (hT : Function.Injective T) :
    let U : Fin (n+1) → ℝˣ := fun i => (T i)⁻¹
    let hU : Function.Injective U := inv_injective.comp hT
    basisHilbert (torusScalar T) (torusScalar_root_ne T hT) M✶ (by rwa [dual_ground]) Bᶜ =
      basisHilbert (torusScalar U) (torusScalar_root_ne U hU) M hM B := by
  intro U hU
  have dM : M✶.E=univ := hM
  have dB := (dual_base_compl M hM).mpr hB
  let A := Classical.choose (basisTangent_witness (torusScalar U) (torusScalar_root_ne U hU) M hM hB)
  let A' := Classical.choose (basisTangent_witness (torusScalar T) (torusScalar_root_ne T hT) M✶ dM dB)
  have E := torusScalar_invert T
  let D : EvalWitness etaLattice ((torusScalar T).comp (MonoidAlgebra.mapDomainRingHom ℚ (invertRoot n)))
      (tangentLattice (fun x => rootEmbed n (Additive.ofMul x)) (convexHull ℝ (basisRays M hB)) 0) :=
    E.symm ▸ A
  let W := (extendEval (invertRoot n) (invertRoot_injective n) (torusScalar T) D).congr
    (dual_tangentLattice M hM hB).symm
  rw [basisHilbert,dite_eq_left dB,basisHilbert,dite_eq_left hB]
  change A'.value = A.value
  rw [EvalWitness.value_unique etaLattice_injective A' W]
  change D.value = A.value
  exact witness_change_ring_value E A

theorem dual_exterior {n : ℕ} (T : Fin (n+2) → ℝˣ) (u v : ℝ) (B : Set (Fin (n+2))) :
    exteriorWeight T u v Bᶜ = exteriorWeight (fun i => (T i)⁻¹) v u B := by
  unfold exteriorWeight
  apply Finset.prod_congr rfl
  intro i _
  by_cases H : i∈B <;> simp [H,Units.val_inv_eq_inv_val,div_eq_mul_inv]

theorem classicalF0_dual {n : ℕ} (M : Matroid (Fin (n+2))) (hM : M.E=univ)
    (T : Fin (n+2) → ℝˣ) (hT : Function.Injective T) (u v : ℝ) :
    classicalF0 T hT M✶ hM u v =
      classicalF0 (fun i => (T i)⁻¹) (inv_injective.comp hT) M hM v u := by
  unfold classicalF0
  simp only [Finset.sum_filter]
  let c : Set (Fin (n+2)) ≃ Set (Fin (n+2)) := {toFun := compl, invFun := compl, left_inv := compl_compl, right_inv := compl_compl}
  rw [←Equiv.sum_comp c]
  apply Finset.sum_congr rfl
  intro B _
  change (if M✶.IsBase Bᶜ then _ else _) = _
  rw [dual_base_compl M hM]
  by_cases H : M.IsBase B
  · rw [ite_eq_left H,ite_eq_left H]
    change basisHilbert (torusScalar T) (torusScalar_root_ne T hT) M✶ hM Bᶜ *
      exteriorWeight T u v Bᶜ = _
    rw [dual_hilbert M hM H T hT,dual_exterior]
  · simp [H]

theorem classicalH_dual {n : ℕ} (M : Matroid (Fin (n+2))) (hM : M.E=univ)
    (hN : ∀ i, M.IsNonloop i) (hC : ∀ i, ¬M.IsColoop i)
    (T : Fin (n+2) → ℝˣ) (hT : Function.Injective T) :
    classicalHPoly M✶ (fun i => (T i : ℝ)) =
      classicalHPoly M (fun i => ((T i)⁻¹ : ℝˣ)) := by
  let U : Fin (n+2) → ℝˣ := fun i => (T i)⁻¹
  have hU : Function.Injective U := inv_injective.comp hT
  have hDC (i) : ¬M✶.IsColoop i := fun H => (M.not_isLoop_iff (hN i).mem_ground).mpr (hN i)
    (dual_isColoop_iff_isLoop.mp H)
  apply Polynomial.funext
  intro x
  rw [classicalHPoly_evaluate M✶ hM hDC T hT,classicalF0_dual M hM T hT]
  rw [←f0Bi_eval U hU M hM, f0Bi_eq_H U hU M hM hN hC, eval_pvToBi]
  congr 1
  ring

#print axioms classicalH_dual
end KiwiLean.Speyer.Structure
