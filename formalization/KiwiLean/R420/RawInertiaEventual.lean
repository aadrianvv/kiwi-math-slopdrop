import KiwiLean.R420.RawInertiaLimit

/-! The two indices are eventually those of the limit if the actual
raw rank is fixed: no choice of numerical indices or signature formula
at the approximating parameters is needed. -/
noncomputable section
namespace KiwiLean.R420.Signature
open Module Filter Topology Matrix
set_option autoImplicit false
variable {E X ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    [FiniteDimensional ℝ E]

theorem inertia_eventual (b : Basis ι ℝ E)
    (A : X → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (F : Filter X)
    (conv : ∀ x y, Tendsto (fun t => A t x y) F (𝓝 (B x y)))
    (sym : ∀ x y, B x y=B y x)
    (symA : ∀ᶠ t in F, ∀ x y, A t x y=A t y x)
    (rank : ∀ᶠ t in F, finrank ℝ (A t).range=finrank ℝ B.range) :
    ∀ᶠ t in F, Inertia (A t) (sigPos (LinearMap.BilinMap.toQuadraticMap B))
       (sigNeg (LinearMap.BilinMap.toQuadraticMap B)) := by
  let M (t : X) : Matrix ι ι ℝ := Matrix.of fun i j => A t (b i) (b j)
  let N : Matrix ι ι ℝ := Matrix.of fun i j => B (b i) (b j)
  have lim : Tendsto M F (𝓝 N) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact conv _ _
  have near := lower_open (A:=matrixForm b) (a:=N) (matrixForm_continuous b)
  filter_upwards [lim near,symA,rank] with t ht hs hr
  change sigPos (LinearMap.BilinMap.toQuadraticMap (matrixForm b N)) ≤
    sigPos (LinearMap.BilinMap.toQuadraticMap (matrixForm b (M t))) ∧
    sigNeg (LinearMap.BilinMap.toQuadraticMap (matrixForm b N)) ≤
    sigNeg (LinearMap.BilinMap.toQuadraticMap (matrixForm b (M t))) at ht
  rw [show matrixForm b N=B from matrixForm_recover b B,
    show matrixForm b (M t)=A t from matrixForm_recover b (A t)] at ht
  have eq := (sum_rank hs).trans (hr.trans (sum_rank sym).symm)
  exact ⟨by omega,by omega⟩

#print axioms inertia_eventual
end KiwiLean.R420.Signature
