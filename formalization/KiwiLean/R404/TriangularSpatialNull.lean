import KiwiLean.R404.TriangularSpatialRounding
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The two discarded subsets of coordinate tuple space are genuinely
Lebesgue-null: coincidences (including the anchor), and coordinates on
the actual equilateral cutoff circle. -/

noncomputable section

open Set Filter MeasureTheory Function
open scoped ENNReal Classical Real BigOperators Topology

namespace KiwiLean.R404.Triangular

private def anchoredCoordinateLinear {m : ℕ} (i : Fin (m+1)) :
    (Fin m → ℝ×ℝ) →ₗ[ℝ] (ℝ×ℝ) :=
  Fin.cases 0 (fun j => LinearMap.proj j) i

private theorem anchoredCoordinateLinear_apply {m : ℕ} (i : Fin (m+1)) (y : Fin m → ℝ×ℝ) :
    anchoredCoordinateLinear i y = Fin.cons (α := fun _ => ℝ×ℝ) 0 y i := by
  refine Fin.cases ?_ (fun _ => ?_) i
  · rfl
  · rfl

private theorem anchoredCoordinateLinear_inj {m : ℕ} :
    Injective (anchoredCoordinateLinear (m := m)) := by
  intro i
  refine Fin.cases ?_ (fun i' => ?_) i
  · intro j
    refine Fin.cases ?_ (fun j' => ?_) j
    · intro _
      rfl
    · intro he
      have h := congrArg (fun L : (Fin m → ℝ×ℝ) →ₗ[ℝ] (ℝ×ℝ) =>
        (L (Pi.single j' ((1,0):ℝ×ℝ))).1) he
      simp only [anchoredCoordinateLinear_apply,Fin.cons_zero,Fin.cons_succ,Pi.single_eq_same,
        Prod.fst_zero] at h
      norm_num at h
  · intro j
    refine Fin.cases ?_ (fun j' => ?_) j
    · intro he
      have h := congrArg (fun L : (Fin m → ℝ×ℝ) →ₗ[ℝ] (ℝ×ℝ) =>
        (L (Pi.single i' ((1,0):ℝ×ℝ))).1) he
      simp only [anchoredCoordinateLinear_apply,Fin.cons_zero,Fin.cons_succ,Pi.single_eq_same,
        Prod.fst_zero] at h
      norm_num at h
    · intro he
      by_contra! hne
      have hne' : j' ≠ i' := fun hj => hne (congrArg Fin.succ hj.symm)
      have h := congrArg (fun L : (Fin m → ℝ×ℝ) →ₗ[ℝ] (ℝ×ℝ) =>
        (L (Pi.single i' ((1,0):ℝ×ℝ))).1) he
      simp only [anchoredCoordinateLinear_apply,Fin.cons_succ,Pi.single_eq_same,
        Pi.single_eq_of_ne hne',Prod.fst_zero] at h
      norm_num at h

theorem ae_anchoredCoordinates_injective (m : ℕ) :
    ∀ᵐ y : Fin m → ℝ×ℝ ∂volume, Injective (Fin.cons (0:ℝ×ℝ) y) := by
  have H (i j : Fin (m+1)) :
      ∀ᵐ y : Fin m → ℝ×ℝ ∂volume, i ≠ j → Fin.cons (α := fun _ => ℝ×ℝ) 0 y i ≠ Fin.cons (α := fun _ => ℝ×ℝ) 0 y j := by
    by_cases h : i=j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · let f := anchoredCoordinateLinear i-anchoredCoordinateLinear j
      have hf : f.ker ≠ ⊤ := by
        rw [ne_eq,LinearMap.ker_eq_top]
        exact sub_ne_zero.mpr (fun he => h (anchoredCoordinateLinear_inj he))
      have hN : ∀ᵐ y ∂volume, y ∉ f.ker := by
        rw [ae_iff]
        simpa only [not_not,SetLike.setOfPred_mem_eq] using Measure.addHaar_submodule volume f.ker hf
      filter_upwards [hN] with y hy _ he
      apply hy
      rw [LinearMap.mem_ker,LinearMap.sub_apply,anchoredCoordinateLinear_apply,
        anchoredCoordinateLinear_apply,he,sub_self]
  have hAll := eventually_all.2 fun i => eventually_all.2 fun j => H i j
  filter_upwards [hAll] with y hy i j he
  by_contra hne
  exact hy i j hne he

def equilateralCoordinatesLinear : (ℝ×ℝ) →ₗ[ℝ] PhysicalPlane where
  toFun := equilateralCoordinates
  map_add' z w := by simp only [equilateralCoordinates,Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' t z := equilateralCoordinates_smul t z

theorem equilateralCoordinates_surjective : Surjective equilateralCoordinates := by
  intro z
  have hS : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let w : ℝ×ℝ := (z 0-z 1/Real.sqrt 3,2*(z 1)/Real.sqrt 3)
  refine ⟨w,?_⟩
  ext i
  fin_cases i <;>
    simp [equilateralCoordinates,equilateral,w,PiLp.add_apply,PiLp.smul_apply] <;> field_simp [hS]
  ring

theorem ae_equilateralNorm_ne (K : ℝ) :
    ∀ᵐ z : ℝ×ℝ ∂volume, ‖equilateralCoordinates z‖ ≠ K := by
  have hTarget : ∀ᵐ z : PhysicalPlane ∂volume, z ∈ (Metric.sphere 0 K)ᶜ := by
    rw [ae_iff]
    simpa only [mem_compl_iff,not_not,Set.ofPred_mem_eq] using
      Measure.addHaar_sphere (volume : Measure PhysicalPlane) 0 K
  have h := (ae_comp_linearMap_mem_iff equilateralCoordinatesLinear
    (volume : Measure (ℝ×ℝ)) (volume : Measure PhysicalPlane)
    equilateralCoordinates_surjective (Metric.isClosed_sphere.measurableSet.compl)).mpr hTarget
  have hEval (z : ℝ×ℝ) : equilateralCoordinatesLinear z = equilateralCoordinates z := rfl
  simpa only [Metric.mem_sphere,mem_compl_iff,dist_zero_right,hEval] using h

theorem ae_tuple_equilateralNorm_ne (K : ℝ) (m : ℕ) :
    ∀ᵐ y : Fin m → ℝ×ℝ ∂volume, ∀ i, ‖equilateralCoordinates (y i)‖ ≠ K := by
  rw [volume_pi]
  apply eventually_all.2
  intro i
  have HT : Tendsto (Function.eval i) (ae (Measure.pi (fun _ : Fin m => (volume : Measure (ℝ×ℝ)))))
      (ae (volume : Measure (ℝ×ℝ))) := Measure.tendsto_eval_ae_ae
  exact HT.eventually (ae_equilateralNorm_ne K)

#print axioms ae_anchoredCoordinates_injective
#print axioms ae_tuple_equilateralNorm_ne

end KiwiLean.R404.Triangular

