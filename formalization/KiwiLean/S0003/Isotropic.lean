import KiwiLean.S0003.AngularLaw
import KiwiLean.S0003.SymmetricLaw

/-! Standard unit normals and the determinant of their row matrix. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {d : ℕ}

def normal (θ : Direction d) : Form d :=
  ∑ i, θ.val i • (ContinuousLinearMap.proj i : Form d)

lemma normal_apply (θ : Direction d) (x : Coord d) :
    normal θ x = ∑ i, θ.val i * x i := by
  simp [normal]

lemma normal_cont : Continuous (normal (d := d)) := by
  unfold normal
  apply continuous_finsetSum
  intro i _
  have K : Continuous (fun θ : Space d => θ i) := PiLp.continuous_apply _ _ _
  exact (K.comp continuous_subtype_val).smul continuous_const

lemma normal_symmetry : Symmetric (uniform d) normal := by
  refine ⟨MeasurableEquiv.neg _,uniform_neg d,fun θ => ?_⟩
  ext x
  change normal (-θ) x = -normal θ x
  rw [normal_apply,normal_apply]
  simp [Finset.sum_neg_distrib]

lemma jac_normal (θ : Fin d → Direction d) :
    jac (fun i => normal (θ i)) =
      |Matrix.det (fun i j => (θ i).val j : Matrix (Fin d) (Fin d) ℝ)| := by
  have E : LinearMap.toMatrix' (rows (fun i => normal (θ i))) =
      (fun i j => (θ i).val j : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change normal (θ i) (Pi.single j 1) = _
    rw [normal_apply]
    simp [Pi.single_apply]
  rw [jac,←LinearMap.det_toMatrix',E]

lemma normal_basis : ∃ t : Fin d → Direction d, jac (fun i => normal (t i)) ≠ 0 := by
  let t (i : Fin d) : Direction d := ⟨EuclideanSpace.single i 1,by
    simp [EuclideanSpace.single,PiLp.norm_single]⟩
  refine ⟨t,?_⟩
  rw [jac_normal]
  have E : (fun i j => (t i).val j : Matrix (Fin d) (Fin d) ℝ) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    simp [t,EuclideanSpace.single,PiLp.single_apply,Matrix.one_apply,eq_comm]
  rw [E,Matrix.det_one,abs_one]
  exact one_ne_zero

end Arrangement
end KiwiLean.S0003
