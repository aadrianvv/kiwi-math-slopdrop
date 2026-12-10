import KiwiLean.Nill.Wave1_1UnimodularVolume
import KiwiLean.Nill.Wave1_1LatticeChart

open Matrix MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace KiwiLean.Wave1_1

def splitFirst (R : Type*) [Semiring R] (d : ℕ) :
    (Fin (d+1) → R) ≃ₗ[R] R × (Fin d → R) where
  toEquiv := (Fin.insertNthEquiv (fun _ => R) 0).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem measurePreserving_splitFirst (d : ℕ) :
    MeasurePreserving (splitFirst ℝ d) := by
  exact volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0

/-- A primitive integral functional really is the first coordinate in a real
Lebesgue-measure-preserving chart extending a lattice isomorphism. -/
theorem exists_measurePreserving_height_chart {d : ℕ}
    (u : (Fin (d+1) → ℤ) →ₗ[ℤ] ℤ) (hu : Function.Surjective u) :
    ∃ (eZ : (Fin (d+1) → ℤ) ≃ₗ[ℤ] ℤ × (Fin d → ℤ))
      (eR : (Fin (d+1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)),
      MeasurePreserving eR ∧
      (∀ x, (eZ x).1 = u x) ∧
      ∀ x : Fin (d+1) → ℤ, eR (fun i => (x i : ℝ)) =
        (((eZ x).1 : ℝ), fun i => ((eZ x).2 i : ℝ)) := by
  obtain ⟨eZ,he⟩ := KiwiLean.Wave1_1LatticeChart.exists_height_chart
    (Pi.basisFun ℤ (Fin (d+1))) u hu
  let e := eZ.trans (splitFirst ℤ d).symm
  let A := LinearMap.toMatrix' e.toLinearMap
  let B := LinearMap.toMatrix' e.symm.toLinearMap
  have hAB : A * B = 1 := by
    dsimp [A, B]
    have hc : e.toLinearMap.comp e.symm.toLinearMap = 1 := by
      apply LinearMap.ext
      intro x
      exact e.apply_symm_apply x
    rw [← LinearMap.toMatrix'_comp, hc, LinearMap.toMatrix'_one]
  let M := A.map (Int.castRingHom ℝ)
  have hdet : M.det ≠ 0 := by
    have hu : IsUnit A.det :=
      IsUnit.of_mul_eq_one B.det (by rw [← Matrix.det_mul,hAB,Matrix.det_one])
    rw [show M.det = (A.det : ℝ) from (RingHom.map_det _ _).symm]
    exact_mod_cast hu.ne_zero
  have hlin : LinearMap.det (Matrix.toLin' M) ≠ 0 := by rwa [LinearMap.det_toLin']
  let r := (Matrix.toLin' M).equivOfDetNeZero hlin
  have hr : MeasurePreserving r := by
    refine ⟨r.toLinearMap.continuous_of_finiteDimensional.measurable, ?_⟩
    ext s hs
    have hm : Measurable r := r.toLinearMap.continuous_of_finiteDimensional.measurable
    rw [Measure.map_apply hm hs]
    exact unimodular_preimage_volume A B hAB s hs
  refine ⟨eZ,r.trans (splitFirst ℝ d),(measurePreserving_splitFirst d).comp hr,he,?_⟩
  intro x
  have hcast : r (fun i => (x i : ℝ)) = fun i => ((e x) i : ℝ) := by
    change Matrix.toLin' M (fun i => (x i : ℝ)) = fun i => ((e x) i : ℝ)
    rw [toLin'_intCast A x,LinearMap.toMatrix'_mulVec]
    rfl
  have e_eq : splitFirst ℤ d (e x) = eZ x := by simp [e]
  change splitFirst ℝ d (r (fun i => (x i : ℝ))) = _
  rw [hcast, ← e_eq]
  rfl

/-- The extension matches a specified real supporting functional whenever it
agrees with it on the lattice. -/
theorem exists_integral_height_chart_for_real_form {d : ℕ}
    (u : (Fin (d+1) → ℤ) →ₗ[ℤ] ℤ) (hu : Function.Surjective u)
    (v : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ)
    (hv : ∀ x : Fin (d+1) → ℤ, v (fun i => (x i : ℝ)) = (u x : ℝ)) :
    ∃ (eZ : (Fin (d+1) → ℤ) ≃ₗ[ℤ] ℤ × (Fin d → ℤ))
      (e : (Fin (d+1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)),
      MeasurePreserving e ∧ (∀ x, (e x).1 = v x) ∧
      (∀ x, e (fun i => (x i:ℝ)) = (((eZ x).1:ℝ),fun i => ((eZ x).2 i : ℝ))) := by
  obtain ⟨eZ,e,hμ,heZ,hcompat⟩ := exists_measurePreserving_height_chart u hu
  refine ⟨eZ,e,hμ,?_,hcompat⟩
  let f := (LinearMap.fst ℝ ℝ (Fin d → ℝ)).comp e.toLinearMap
  have eq : f = v := by
    apply (Pi.basisFun ℝ (Fin (d+1))).ext
    intro i
    let x : Fin (d+1) → ℤ := Pi.single i (1 : ℤ)
    have hx : (fun j => (x j : ℝ)) = (Pi.basisFun ℝ (Fin (d+1))) i := by
      ext j
      simp only [x, Pi.basisFun_apply]
      by_cases h : j = i
      · subst j
        simp
      · simp [Pi.single_eq_of_ne h]
    rw [← hx]
    change (e (fun j => (x j : ℝ))).1 = _
    rw [hcompat,hv,heZ]
  intro x
  exact DFunLike.congr_fun eq x

theorem exists_height_chart_for_real_form {d : ℕ}
    (u : (Fin (d+1) → ℤ) →ₗ[ℤ] ℤ) (hu : Function.Surjective u)
    (v : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ)
    (hv : ∀ x : Fin (d+1) → ℤ, v (fun i => (x i : ℝ)) = (u x : ℝ)) :
    ∃ e : (Fin (d+1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin d → ℝ),
      MeasurePreserving e ∧ ∀ x, (e x).1 = v x := by
  obtain ⟨_,e,hμ,hE,_⟩ := exists_integral_height_chart_for_real_form u hu v hv
  exact ⟨e,hμ,hE⟩

#print axioms exists_height_chart_for_real_form
#print axioms exists_measurePreserving_height_chart
end KiwiLean.Wave1_1

