import KiwiLean.R420.DualPerturbationBound
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Equivalence of the native centered row condition plus full rank
with the positive unit-sphere test used for uniform dual compactness. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Metric Filter Topology Matrix Set Module
set_option autoImplicit false
variable {V : Type*} {d : ℕ}

theorem rayRead_eq_sum (M : Matrix (Fin d) V ℝ) (x : Fin d → ℝ) :
    rayRead M x = ∑ i, x i • M i := by
  ext v
  simp [rayRead,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem sphere_positive_of_center_rank [Fintype V] (M : Matrix (Fin d) V ℝ)
    (rank : finrank ℝ (Submodule.span ℝ (Set.range M)) = d)
    (center : ∀ b ∈ Submodule.span ℝ (Set.range M), (∀ v, 0 ≤ b v) → b=0) :
    ∀ x ∈ sphere (0 : Fin d → ℝ) 1, ∃ v, 0 < rayRead M x v := by
  intro x hx
  by_contra! h
  have b : rayRead M x ∈ Submodule.span ℝ (Set.range M) := by
    rw [rayRead_eq_sum]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  have eq := center (-rayRead M x) (Submodule.neg_mem _ b) (fun v => neg_nonneg.mpr (h v))
  have zn : rayRead M x = 0 := neg_eq_zero.mp eq
  have independent : LinearIndependent ℝ M := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    simp [Set.finrank,rank]
  rw [rayRead_eq_sum] at zn
  have all := Fintype.linearIndependent_iff.mp independent x zn
  have zero : x=0 := funext all
  rw [zero,mem_sphere,dist_self] at hx
  norm_num at hx

theorem sphere_positive_implies_center_rank [Fintype V] (M : Matrix (Fin d) V ℝ)
    (good : ∀ x ∈ sphere (0 : Fin d → ℝ) 1, ∃ v, 0 < rayRead M x v) :
    finrank ℝ (Submodule.span ℝ (Set.range M))=d ∧
    (∀ b ∈ Submodule.span ℝ (Set.range M), (∀ v, 0≤b v) → b=0) := by
  have readpos : ∀ x : Fin d → ℝ, x≠0 → ∃ v, 0 < rayRead M x v := by
    intro x nz
    have p : 0<‖x‖ := norm_pos_iff.mpr nz
    have unit : ‖x‖⁻¹ • x ∈ sphere (0 : Fin d → ℝ) 1 := by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),
        inv_mul_cancel₀ p.ne']
    obtain ⟨v,hv⟩ := good _ unit
    rw [read_smul] at hv
    exact ⟨v,pos_of_mul_pos_right hv (inv_nonneg.mpr p.le)⟩
  have independent : LinearIndependent ℝ M := by
    apply Fintype.linearIndependent_iff.mpr
    intro x zero
    have xx : x=0 := by
      by_contra hn
      obtain ⟨v,hv⟩ := readpos x hn
      rw [show rayRead M x = 0 by rw [rayRead_eq_sum,zero]] at hv
      simp at hv
    intro i
    rw [xx]
    rfl
  refine ⟨?_,?_⟩
  · have eq := linearIndependent_iff_card_eq_finrank_span.mp independent
    simpa [Set.finrank] using eq.symm
  · intro b hb pos
    obtain ⟨x,xe⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hb
    have ex : rayRead M x = b := by rw [rayRead_eq_sum,xe]
    by_contra bn
    have nx : -x≠0 := by
      intro hx
      have xx := neg_eq_zero.mp hx
      apply bn
      rw [← ex,xx,rayRead_eq_sum]
      simp
    obtain ⟨v,hv⟩ := readpos (-x) nx
    have e : rayRead M (-x) v = -b v := by
      rw [← neg_one_smul ℝ x,read_smul,ex]
      ring
    rw [e] at hv
    linarith [pos v]

/-- A small perturbation of full-rank centered rays is still full rank
and centered, not merely bounded with a fixed auxiliary constant. -/
theorem centered_rank_open [Fintype V] (M : Matrix (Fin d) V ℝ)
    (rank : finrank ℝ (Submodule.span ℝ (Set.range M)) = d)
    (center : ∀ b ∈ Submodule.span ℝ (Set.range M), (∀ v, 0 ≤ b v) → b=0) :
    ∀ᶠ N in 𝓝 M, finrank ℝ (Submodule.span ℝ (Set.range N))=d ∧
      (∀ b ∈ Submodule.span ℝ (Set.range N), (∀ v, 0≤b v) → b=0) := by
  obtain ⟨ε,pe,h⟩ := uniform_positive M (sphere_positive_of_center_rank M rank center)
  filter_upwards [h] with N hN
  exact sphere_positive_implies_center_rank N (fun x hx =>
    let ⟨v,hv⟩ := hN x hx
    ⟨v,pe.trans hv⟩)

#print axioms centered_rank_open
end KiwiLean.R420.Wall
