module

public import KiwiLean.S0256.Radius
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace KiwiLean.S0256

open Module
open scoped BigOperators Topology Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section

theorem abs_det_toMatrix_orthonormalBasis_le
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = n)] (b : OrthonormalBasis (Fin n) ℝ E)
    (T : E →ₗ[ℝ] E) :
    |(LinearMap.toMatrix b.toBasis b.toBasis T).det| ≤ ∏ j, ‖T (b j)‖ := by
  let o : Orientation ℝ E (Fin n) := b.toBasis.orientation
  have h := o.abs_volumeForm_apply_le (fun j => T (b j))
  rw [o.volumeForm_robust' b, Module.Basis.det_apply] at h
  have hmat : b.toBasis.toMatrix (fun j => T (b j)) =
      LinearMap.toMatrix b.toBasis b.toBasis T := by
    ext i j
    simp [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  rwa [hmat] at h

theorem det_toMatrix_orthonormalBasis_toEuclideanLin {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (LinearMap.toMatrix b.toBasis b.toBasis (Matrix.toEuclideanLin A)).det = A.det := by
  let T := Matrix.toEuclideanLin A
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  calc
    _ = LinearMap.det T := LinearMap.det_toMatrix _ _
    _ = (LinearMap.toMatrix e e T).det := (LinearMap.det_toMatrix _ _).symm
    _ = A.det := by
      rw [show T = Matrix.toLin e e A from rfl, LinearMap.toMatrix_toLin]

theorem abs_det_le_prod_norm_image_orthonormalBasis {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ j, ‖Matrix.toEuclideanLin A (b j)‖ := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩
  rw [← det_toMatrix_orthonormalBasis_toEuclideanLin b A]
  exact abs_det_toMatrix_orthonormalBasis_le b (Matrix.toEuclideanLin A)

theorem exists_orthonormalBasis_zero_eq {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), b 0 = x := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun _ => x
  have hv : Orthonormal ℝ (Set.domRestrict ({0} : Set (Fin n)) v) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    have hi : i = ⟨0, by simp⟩ := Subsingleton.elim _ _
    subst i
    exact hx
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp) hv
  exact ⟨b, hb 0 (by simp)⟩

end

end KiwiLean.S0256
