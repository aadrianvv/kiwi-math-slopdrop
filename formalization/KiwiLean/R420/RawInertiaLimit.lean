import KiwiLean.R420.Inertia
import Mathlib.Topology.Instances.Matrix

/-! A constant-rank signature passes to a limit of not necessarily
nonsingular raw representatives. Only entrywise convergence is needed;
the quotient and its radical may vary. -/
noncomputable section
namespace KiwiLean.R420.Signature
open Module Filter Topology Matrix
set_option autoImplicit false
variable {E X ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι]

def matrixForm (b : Basis ι ℝ E) (M : Matrix ι ι ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  ∑ i, ∑ j, M i j • (b.coord i).smulRight (b.coord j)

theorem matrixForm_apply (b : Basis ι ℝ E) (M : Matrix ι ι ℝ) (x y : E) :
    matrixForm b M x y = ∑ i, ∑ j, M i j * (b.repr x i * b.repr y j) := by
  simp [matrixForm,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
    smul_eq_mul,Basis.coord_apply]

theorem matrixForm_recover (b : Basis ι ℝ E) (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    matrixForm b (Matrix.of fun i j => A (b i) (b j)) = A := by
  ext x y
  rw [matrixForm_apply]
  simp only [Matrix.of_apply]
  calc
    _ = A (∑ i,b.repr x i • b i) (∑ j,b.repr y j • b j) := by
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = A x y := by rw [b.sum_repr,b.sum_repr]

theorem matrixForm_continuous (b : Basis ι ℝ E) (x y : E) :
    Continuous (fun M : Matrix ι ι ℝ => matrixForm b M x y) := by
  simp only [matrixForm_apply]
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j : Continuous (fun z : ι→ℝ => z j)).comp
    (continuous_apply i : Continuous (fun A : Matrix ι ι ℝ => A i))).mul continuous_const

theorem inertia_limit [FiniteDimensional ℝ E] (b : Basis ι ℝ E)
    (A : X → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (F : Filter X) [NeBot F] {p n : ℕ}
    (conv : ∀ x y, Tendsto (fun t => A t x y) F (𝓝 (B x y)))
    (generic : ∀ᶠ t in F, Inertia (A t) p n)
    (sym : ∀ x y, B x y=B y x) (rank : finrank ℝ B.range=p+n) :
    Inertia B p n := by
  let M (t : X) : Matrix ι ι ℝ := Matrix.of fun i j => A t (b i) (b j)
  let N : Matrix ι ι ℝ := Matrix.of fun i j => B (b i) (b j)
  have lim : Tendsto M F (𝓝 N) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact conv _ _
  have near := lower_open (A:=matrixForm b) (a:=N) (matrixForm_continuous b)
  have both : ∀ᶠ t in F, sigPos (LinearMap.BilinMap.toQuadraticMap B) ≤ p ∧
      sigNeg (LinearMap.BilinMap.toQuadraticMap B) ≤ n := by
    filter_upwards [lim near,generic] with t ht ht'
    change sigPos (LinearMap.BilinMap.toQuadraticMap (matrixForm b N)) ≤
      sigPos (LinearMap.BilinMap.toQuadraticMap (matrixForm b (M t))) ∧
      sigNeg (LinearMap.BilinMap.toQuadraticMap (matrixForm b N)) ≤
      sigNeg (LinearMap.BilinMap.toQuadraticMap (matrixForm b (M t))) at ht
    rw [show matrixForm b N=B from matrixForm_recover b B,
      show matrixForm b (M t)=A t from matrixForm_recover b (A t),ht'.1,ht'.2] at ht
    exact ht
  obtain ⟨_,h⟩ := both.exists
  have sum := (sum_rank sym).trans rank
  exact ⟨by omega,by omega⟩

#print axioms inertia_limit
end KiwiLean.R420.Signature
