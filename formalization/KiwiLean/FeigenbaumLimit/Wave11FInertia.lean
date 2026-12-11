import KiwiLean.FeigenbaumLimit.Wave11FQuadratic

namespace KiwiLean.Wave11F
open scoped Matrix BigOperators RealInnerProductSpace
open Matrix
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℝ} (hA : A.IsHermitian) (t : ℝ)

abbrev Low := {i : V // hA.eigenvalues i≤t}

def lowCoord : EuclideanSpace ℝ V →ₗ[ℝ] (Low hA t → ℝ) :=
  LinearMap.pi fun i => (LinearMap.proj i.val).comp
    ((WithLp.linearEquiv 2 ℝ (V → ℝ)).toLinearMap.comp hA.eigenvectorBasis.repr.toLinearEquiv.toLinearMap)

theorem lowCoord_apply (v : EuclideanSpace ℝ V) (i : Low hA t) :
    lowCoord hA t v i=hA.eigenvectorBasis.repr v i.val := rfl

theorem positive_of_lowCoord_zero {v : EuclideanSpace ℝ V} (hv : v≠0)
    (hz : lowCoord hA t v=0) :
    0<matrixQuad A v-t*⟪v,v⟫ := by
  rw [matrixQuad_spectral hA]
  classical
  have hn (i : V) : hA.eigenvalues i≤t → hA.eigenvectorBasis.repr v i=0 := by
    intro hi
    exact congrFun hz ⟨i,hi⟩
  have H (i : V) : 0≤(hA.eigenvalues i-t)*(hA.eigenvectorBasis.repr v i)^2 := by
    by_cases h : hA.eigenvalues i≤t
    · simp [hn i h]
    · exact mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sq_nonneg _)
  obtain ⟨i,hi⟩ : ∃ i,hA.eigenvectorBasis.repr v i≠0 := by
    by_contra! h
    apply hv
    apply hA.eigenvectorBasis.repr.injective
    ext i
    simpa using h i
  have hlt : t<hA.eigenvalues i := lt_of_not_ge (fun h => hi (hn i h))
  exact Finset.sum_pos' (fun i _ => H i) ⟨i,Finset.mem_univ _,mul_pos (sub_pos.mpr hlt) (sq_pos_of_ne_zero hi)⟩

theorem lowCoord_comp_injective {D : Type*} [AddCommGroup D] [Module ℝ D]
    (F : D →ₗ[ℝ] EuclideanSpace ℝ V) (hF : Function.Injective F)
    (hq : ∀ v,matrixQuad A (F v)-t*⟪F v,F v⟫≤0) :
    Function.Injective ((lowCoord hA t).comp F) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro d hd
  have HE : lowCoord hA t (F d)=0 := hd
  by_contra hn
  have hne : F d≠0 := fun h => hn (hF (by simpa only [map_zero] using h))
  exact (not_lt_of_ge (hq d)) (positive_of_lowCoord_zero hA t hne HE)

theorem nonpositive_dimension_bound {D : Type*} [AddCommGroup D] [Module ℝ D]
    (F : D →ₗ[ℝ] EuclideanSpace ℝ V) (hF : Function.Injective F)
    (hq : ∀ v,matrixQuad A (F v)-t*⟪F v,F v⟫≤0) :
    Module.finrank ℝ D≤Fintype.card (Low hA t) := by
  classical
  simpa only [Module.finrank_fintype_fun_eq_card] using
    (LinearMap.finrank_le_finrank_of_injective (lowCoord_comp_injective hA t F hF hq))

#print axioms nonpositive_dimension_bound
end
end KiwiLean.Wave11F
