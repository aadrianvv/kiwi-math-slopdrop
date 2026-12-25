import KiwiLean.R420.DualPerturbationBound
import Mathlib.Topology.Instances.Matrix

/-! Continuity of each genuine facet's normalized exposing row, and exact
retention of its signs in a sufficiently small neighborhood. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Metric Filter Topology Matrix Set
set_option autoImplicit false
variable {V : Type*} {d : ℕ}

def faceMatrix (M : Matrix (Fin d) V ℝ) (f : Fin d ↪ V) : Matrix (Fin d) (Fin d) ℝ :=
  (M.submatrix id f).transpose

def faceRow (M : Matrix (Fin d) V ℝ) (f : Fin d ↪ V) : Fin d → ℝ :=
  (faceMatrix M f)⁻¹ *ᵥ (1 : Fin d → ℝ)

theorem faceMatrix_cont (f : Fin d ↪ V) :
    Continuous (fun M : Matrix (Fin d) V ℝ => faceMatrix M f) := by
  apply continuous_matrix
  intro i j
  exact (continuous_apply (f i)).comp (continuous_apply j)

theorem faceRow_cont {M : Matrix (Fin d) V ℝ} (f : Fin d ↪ V)
    (nz : (faceMatrix M f).det ≠ 0) : ContinuousAt (fun N => faceRow N f) M := by
  have invc : ContinuousAt (fun N : Matrix (Fin d) V ℝ => (faceMatrix N f)⁻¹) M := by
    have k : ContinuousAt (fun A : Matrix (Fin d) (Fin d) ℝ => A⁻¹) (faceMatrix M f) := by
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ nz
    have h : ContinuousAt (fun N : Matrix (Fin d) V ℝ => faceMatrix N f) M := (faceMatrix_cont f).continuousAt
    exact ContinuousAt.comp (f := fun N : Matrix (Fin d) V ℝ => faceMatrix N f) (x := M) k h
  have cont : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => A *ᵥ (1 : Fin d → ℝ)) := by
    apply continuous_pi
    intro i
    simp only [mulVec,dotProduct,Pi.one_apply,mul_one]
    exact continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).comp (continuous_apply i)
  exact cont.continuousAt.comp invc

theorem faceRow_reads {M : Matrix (Fin d) V ℝ} (f : Fin d ↪ V)
    (nz : (faceMatrix M f).det ≠ 0) (i : Fin d) : rayRead M (faceRow M f) (f i)=1 := by
  have e : faceMatrix M f *ᵥ faceRow M f = 1 := by
    rw [faceRow, mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nz),
      Matrix.one_mulVec]
  have z := congrFun e i
  simpa only [rayRead,faceMatrix,Matrix.mulVec,dotProduct,transpose_apply,
    submatrix_apply,id_eq,Pi.one_apply,mul_comm] using z

theorem faceRow_unique {M : Matrix (Fin d) V ℝ} (f : Fin d ↪ V)
    (nz : (faceMatrix M f).det ≠ 0) (x : Fin d → ℝ)
    (hit : ∀ i, rayRead M x (f i)=1) : x = faceRow M f := by
  have e : faceMatrix M f *ᵥ x = 1 := by
    ext i
    simpa only [rayRead,faceMatrix,Matrix.mulVec,dotProduct,transpose_apply,
      submatrix_apply,id_eq,Pi.one_apply,mul_comm] using hit i
  unfold faceRow
  rw [← e,mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr nz),
    Matrix.one_mulVec]

theorem exact_facet_retained [Fintype V] (M : Matrix (Fin d) V ℝ) (f : Fin d ↪ V)
    (nz : (faceMatrix M f).det ≠ 0) (strict : ∀ v ∉ Set.range f, rayRead M (faceRow M f) v < 1) :
    ∀ᶠ N in 𝓝 M, (faceMatrix N f).det ≠ 0 ∧
      (∀ i, rayRead N (faceRow N f) (f i)=1) ∧
      (∀ v ∉ Set.range f, rayRead N (faceRow N f) v < 1) := by
  have detc : ContinuousAt (fun N => (faceMatrix N f).det) M := ((faceMatrix_cont f).matrix_det).continuousAt
  have nd : ∀ᶠ N in 𝓝 M, (faceMatrix N f).det ≠ 0 := by
    exact detc ((isClosed_singleton (X:=ℝ) (x:=0)).isOpen_compl.mem_nhds nz)
  have st : ∀ᶠ N in 𝓝 M, ∀ v ∉ Set.range f, rayRead N (faceRow N f) v < 1 := by
    apply eventually_all.mpr
    intro v
    by_cases h : v ∈ Set.range f
    · exact .of_forall fun _ h' => (h' h).elim
    have c : ContinuousAt (fun N => rayRead N (faceRow N f) v) M := (read_cont v).continuousAt.comp (continuous_id.continuousAt.prodMk
      (faceRow_cont f nz))
    filter_upwards [c.eventually_lt_const (strict v h)] with N hN _ using hN
  filter_upwards [nd,st] with N h hs using ⟨h,fun i => faceRow_reads f h i,hs⟩

#print axioms exact_facet_retained
end KiwiLean.R420.Wall
