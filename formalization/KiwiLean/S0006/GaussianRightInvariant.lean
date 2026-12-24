import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Right-orthogonal invariance of an actual rectangular iid Gaussian matrix.
Rows and columns are related by a proved equality of product measures. -/
namespace KiwiLean.S0006
open MeasureTheory MeasureTheory.Measure ProbabilityTheory WithLp
set_option linter.unusedSectionVars false

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def gaussianColumns (I J : Type*) [Fintype I] [Fintype J] :
    Measure (J → EuclideanSpace ℝ I) :=
  Measure.pi (fun _ : J => stdGaussian (EuclideanSpace ℝ I))

noncomputable def rawGauss (I J : Type*) [Fintype I] [Fintype J] : Measure (I → J → ℝ) :=
  Measure.pi (fun _ : I => Measure.pi (fun _ : J => gaussianReal 0 1))

theorem rawGauss_transpose :
    (rawGauss I J).map (fun w : I → J → ℝ => fun j i => w i j) = rawGauss J I := by
  let C := MeasurableEquiv.curry I J ℝ
  let D := MeasurableEquiv.curry J I ℝ
  let S := MeasurableEquiv.piCongrLeft (fun _ : J × I => ℝ) (Equiv.prodComm I J)
  have hC := infinitePi_map_curry_symm (fun (_ : I) (_ : J) => gaussianReal 0 1)
  have hD := infinitePi_map_curry (fun (_ : J) (_ : I) => gaussianReal 0 1)
  simp only [infinitePi_eq_pi] at hC hD
  have hS := Measure.pi_map_piCongrLeft (Equiv.prodComm I J) (fun _ : J × I => gaussianReal 0 1)
  have he : (fun w : I → J → ℝ => fun j i => w i j) = D ∘ S ∘ C.symm := by
    funext w j i
    rfl
  change (rawGauss I J).map _ = _
  rw [he, ← Measure.map_map D.measurable (S.measurable.comp C.symm.measurable),
      ← Measure.map_map S.measurable C.symm.measurable]
  change (((rawGauss I J).map (MeasurableEquiv.curry I J ℝ).symm).map S).map D = _
  rw [show (rawGauss I J).map (MeasurableEquiv.curry I J ℝ).symm =
      Measure.pi (fun _ : I × J => gaussianReal 0 1) from hC]
  -- S reindexes independent Gaussian entries.
  change ((Measure.pi (fun _ : I × J => gaussianReal 0 1)).map
     (MeasurableEquiv.piCongrLeft (fun _ : J × I => ℝ) (Equiv.prodComm I J))).map D = _
  rw [hS]
  exact hD

noncomputable def asRows (w : J → EuclideanSpace ℝ I) : I → EuclideanSpace ℝ J :=
  fun i => toLp 2 (fun j => (w j) i)

noncomputable def asColumns (w : I → EuclideanSpace ℝ J) : J → EuclideanSpace ℝ I :=
  fun j => toLp 2 (fun i => (w i) j)

lemma asRows_measurable : Measurable (asRows : (J → EuclideanSpace ℝ I) → I → EuclideanSpace ℝ J) := by
  unfold asRows
  fun_prop

lemma asColumns_eq_asRows : (asColumns : (I → EuclideanSpace ℝ J) → J → EuclideanSpace ℝ I) =
    (asRows : (I → EuclideanSpace ℝ J) → J → EuclideanSpace ℝ I) := rfl

theorem gaussianColumns_asRows : (gaussianColumns I J).map asRows = gaussianColumns J I := by
  classical
  have h₁ : (gaussianColumns I J).map (fun w : J → EuclideanSpace ℝ I => fun j => ofLp (w j)) =
      rawGauss J I := by
    unfold gaussianColumns rawGauss
    rw [Measure.pi_map_pi (f := fun _ => ofLp) (fun _ => (by fun_prop : Measurable (ofLp (p:=2))).aemeasurable)]
    congr 1
    funext j
    rw [← map_pi_eq_stdGaussian,Measure.map_map (by fun_prop) (by fun_prop)]
    change (Measure.pi (fun _ : I => gaussianReal 0 1)).map id = _
    exact Measure.map_id
  have h₂ : (rawGauss I J).map (fun x : I → J → ℝ => fun i => toLp 2 (x i)) =
      gaussianColumns J I := by
    unfold rawGauss gaussianColumns
    rw [Measure.pi_map_pi (f := fun _ => toLp 2) (fun _ => (by fun_prop : Measurable (toLp 2)).aemeasurable)]
    congr 1
    funext i
    exact map_pi_eq_stdGaussian
  rw [← h₂,← rawGauss_transpose (I:=J) (J:=I),←h₁]
  rw [Measure.map_map (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

noncomputable def rotateRows (u : EuclideanSpace ℝ J ≃ₗᵢ[ℝ] EuclideanSpace ℝ J)
    (w : J → EuclideanSpace ℝ I) : J → EuclideanSpace ℝ I :=
  asColumns (fun i => u (asRows w i))

theorem gaussianColumns_rightInvariant (u : EuclideanSpace ℝ J ≃ₗᵢ[ℝ] EuclideanSpace ℝ J) :
    (gaussianColumns I J).map (rotateRows u) = gaussianColumns I J := by
  have hm : Measurable (fun w : I → EuclideanSpace ℝ J => fun i => u (w i)) := by fun_prop
  have hU : (gaussianColumns J I).map (fun w : I → EuclideanSpace ℝ J => fun i => u (w i)) =
      gaussianColumns J I := by
    unfold gaussianColumns
    rw [Measure.pi_map_pi (f := fun _ => u) (fun _ => u.continuous.measurable.aemeasurable)]
    congr 1
    funext i
    exact stdGaussian_map u
  have he : (rotateRows u : (J → EuclideanSpace ℝ I) → J → EuclideanSpace ℝ I) =
      asColumns ∘ (fun w : I → EuclideanSpace ℝ J => fun i => u (w i)) ∘ asRows := rfl
  rw [asColumns_eq_asRows] at he
  rw [he,← Measure.map_map (asRows_measurable (I:=J) (J:=I)) (hm.comp asRows_measurable),
    ← Measure.map_map hm asRows_measurable,gaussianColumns_asRows,hU,gaussianColumns_asRows]

#print axioms gaussianColumns_rightInvariant
end KiwiLean.S0006
