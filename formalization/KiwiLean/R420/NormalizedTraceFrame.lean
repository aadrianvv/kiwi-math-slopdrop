import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-! Continuity of a uniquely normalized functional on a moving frame
without imposing any topology on the underlying raw vector space.
Moving frame vectors need only have continuous coordinates. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Matrix Filter Topology Module
set_option autoImplicit false
variable {X E ι : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E]

theorem normalized_frame_limit (b : Basis ι ℝ E) (frame : X → ι → E)
    (L : X → E →ₗ[ℝ] ℝ) (value : ι → ℝ) (F : Filter X)
    (hm : Tendsto (fun x => (fun i j => b.repr (frame x i) j : Matrix ι ι ℝ)) F (𝓝 (1 : Matrix ι ι ℝ)))
    (eq : ∀ᶠ x in F, ∀ i, L x (frame x i) = value i) (e : E) :
    Tendsto (fun x => L x e) F (𝓝 (∑ j, b.repr e j * value j)) := by
  let M (x : X) : Matrix ι ι ℝ := fun i j => b.repr (frame x i) j
  let l (x : X) : ι → ℝ := fun j => L x (b j)
  have read (x : X) (p : E) : L x p = ∑ j, b.repr p j * l x j := by
    calc
      L x p = L x (∑ j, b.repr p j • b j) := congrArg (L x) (b.sum_repr p).symm
      _ = _ := by simp only [map_sum,map_smul,l,smul_eq_mul]
  have A : ∀ᶠ x in F, M x *ᵥ l x = value := by
    filter_upwards [eq] with x hx
    ext i
    rw [← hx i,read]
    rfl
  have invc : ContinuousAt (fun A : Matrix ι ι ℝ => A⁻¹) 1 := by
    apply continuousAt_matrix_inv
    rw [Matrix.det_one,Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have lim : Tendsto (fun x => (M x)⁻¹) F (𝓝 (1 : Matrix ι ι ℝ)) := by
    have hm' : Tendsto M F (𝓝 (1 : Matrix ι ι ℝ)) := hm
    change Tendsto ((fun A : Matrix ι ι ℝ => A⁻¹) ∘ M) F (𝓝 (1 : Matrix ι ι ℝ))
    simpa using invc.tendsto.comp hm'
  have nd : ∀ᶠ x in F, (M x).det ≠ 0 := by
    have dlim : Tendsto (fun x => (M x).det) F (𝓝 (1 : ℝ)) := by
      have hm' : Tendsto M F (𝓝 (1 : Matrix ι ι ℝ)) := hm
      change Tendsto ((fun A : Matrix ι ι ℝ => A.det) ∘ M) F (𝓝 1)
      have dc : ContinuousAt (fun A : Matrix ι ι ℝ => A.det) (1 : Matrix ι ι ℝ) := continuous_id.matrix_det.continuousAt
      have dd := dc.tendsto.comp hm'
      rwa [Matrix.det_one] at dd
    exact dlim ((isClosed_singleton (X:=ℝ) (x:=0)).isOpen_compl.mem_nhds one_ne_zero)
  have c : Continuous (fun A : Matrix ι ι ℝ => A *ᵥ value) := by
    apply continuous_pi
    intro i
    simp only [mulVec,dotProduct]
    exact continuous_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j : Continuous (fun z : ι→ℝ => z j)).comp
        (continuous_apply i : Continuous (fun A : Matrix ι ι ℝ => A i))).mul continuous_const
  have ll : Tendsto l F (𝓝 value) := by
    have lim' : Tendsto (fun x => (M x)⁻¹ *ᵥ value) F (𝓝 value) := by
      simpa [Function.comp_def] using c.continuousAt.tendsto.comp lim
    apply lim'.congr'
    filter_upwards [A,nd] with x ha hn
    rw [← ha,mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]
  have c' : Continuous (fun y : ι → ℝ => ∑ j, b.repr e j * y j) :=
    continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)
  have h := c'.continuousAt.tendsto.comp ll
  apply h.congr'
  exact .of_forall fun x => (read x e).symm

#print axioms normalized_frame_limit
end KiwiLean.R420.Wall
