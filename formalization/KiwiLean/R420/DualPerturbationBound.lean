import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-! Uniform compactness of the literal dual polyhedra under perturbation of
the rays. For a centered, full row-rank ray matrix, bounds are common for
all nearby matrices, including matrices with singular nonfacial minors. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Metric Filter Topology Matrix Set
set_option autoImplicit false
variable {V : Type*} {d : ℕ}

def rayRead (M : Matrix (Fin d) V ℝ) (x : Fin d → ℝ) (v : V) : ℝ :=
  ∑ i, x i * M i v

theorem read_cont (v : V) :
    Continuous (fun z : Matrix (Fin d) V ℝ × (Fin d → ℝ) => rayRead z.1 z.2 v) := by
  unfold rayRead
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp continuous_snd).mul
    ((continuous_apply v).comp ((continuous_apply i).comp continuous_fst))

theorem read_smul (M : Matrix (Fin d) V ℝ) (a : ℝ) (x : Fin d → ℝ) (v : V) :
    rayRead M (a • x) v = a * rayRead M x v := by
  unfold rayRead
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem uniform_positive (M : Matrix (Fin d) V ℝ)
    (center : ∀ x ∈ sphere (0 : Fin d → ℝ) 1, ∃ v, 0 < rayRead M x v) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ N in 𝓝 M, ∀ x ∈ sphere (0 : Fin d → ℝ) 1,
      ∃ v, ε < rayRead N x v := by
  have a : ∀ᶠ e : ℝ in 𝓝 0, ∀ x ∈ sphere (0 : Fin d → ℝ) 1,
      ∃ v, e < rayRead M x v := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨v,hv⟩ := center x hx
    have cont : Continuous (fun z : ℝ × (Fin d → ℝ) => rayRead M z.2 v) :=
      (read_cont v).comp (continuous_const.prodMk continuous_snd)
    filter_upwards [(isOpen_lt continuous_fst cont).mem_nhds hv] with z hz
    exact ⟨v,hz⟩
  obtain ⟨δ,pδ,sub⟩ := Metric.mem_nhds_iff.mp a
  let ε := δ/2
  have pe : 0<ε := by dsimp [ε]; linarith
  have hε : ∀ x ∈ sphere (0 : Fin d → ℝ) 1, ∃ v, ε < rayRead M x v := by
    apply sub
    rw [mem_ball,dist_zero_right,Real.norm_of_nonneg pe.le]
    dsimp [ε]
    linarith
  refine ⟨ε,pe,?_⟩
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro x hx
  obtain ⟨v,hv⟩ := hε x hx
  filter_upwards [(isOpen_lt continuous_const (read_cont v)).mem_nhds hv] with z hz
  exact ⟨v,hz⟩

theorem dual_uniform_bound (M : Matrix (Fin d) V ℝ)
    (center : ∀ x ∈ sphere (0 : Fin d → ℝ) 1, ∃ v, 0 < rayRead M x v) :
    ∃ R : ℝ, 0<R ∧ ∀ᶠ N in 𝓝 M, ∀ x : Fin d → ℝ,
      (∀ v, rayRead N x v ≤ 1) → x ∈ closedBall (0 : Fin d → ℝ) R := by
  obtain ⟨ε,pe,h⟩ := uniform_positive M center
  refine ⟨ε⁻¹, inv_pos.mpr pe,?_⟩
  filter_upwards [h] with N hN
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! contra
  have p : 0<‖x‖ := (inv_pos.mpr pe).trans contra
  have unit : ‖x‖⁻¹ • x ∈ sphere (0 : Fin d → ℝ) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),
      inv_mul_cancel₀ p.ne']
  obtain ⟨v,hv⟩ := hN _ unit
  rw [read_smul,mul_comm,← div_eq_mul_inv,lt_div_iff₀ p] at hv
  have t := mul_lt_mul_of_pos_left contra pe
  rw [mul_inv_cancel₀ pe.ne'] at t
  linarith [hx v]

/-- At the original centered configuration a nonfacial tight set cannot
become feasible under sufficiently small perturbations. No inverse of its
original ray minor is needed. -/
theorem no_new_tight_set (M : Matrix (Fin d) V ℝ)
    (center : ∀ x ∈ sphere (0 : Fin d → ℝ) 1, ∃ v, 0 < rayRead M x v)
    (S : Finset V)
    (bad : ∀ x : Fin d → ℝ, ¬ ((∀ v, rayRead M x v ≤ 1) ∧
                               (∀ v ∈ S, rayRead M x v = 1))) :
    ∀ᶠ N in 𝓝 M, ∀ x : Fin d → ℝ, ¬ ((∀ v, rayRead N x v ≤ 1) ∧
                               (∀ v ∈ S, rayRead N x v = 1)) := by
  obtain ⟨R,pR,hu⟩ := dual_uniform_bound M center
  have h : ∀ᶠ N in 𝓝 M, ∀ x ∈ closedBall (0 : Fin d → ℝ) R,
      ¬ ((∀ v, rayRead N x v ≤ 1) ∧ (∀ v ∈ S, rayRead N x v = 1)) := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro x hx
    by_cases hax : ∀ v, rayRead M x v ≤ 1
    · have hnot : ¬ ∀ v ∈ S, rayRead M x v = 1 := fun k => bad x ⟨hax,k⟩
      push Not at hnot
      obtain ⟨v,hv,neq⟩ := hnot
      filter_upwards [(isClosed_eq (read_cont v) continuous_const).isOpen_compl.mem_nhds neq] with z hz
      exact fun q => hz (q.2 v hv)
    · push Not at hax
      obtain ⟨v,hv⟩ := hax
      filter_upwards [(isOpen_lt continuous_const (read_cont v)).mem_nhds hv] with z hz
      exact fun q => hz.not_ge (q.1 v)
  filter_upwards [hu,h] with N hn hb
  intro x hx
  exact hb x (hn x hx.1) hx

#print axioms dual_uniform_bound
#print axioms no_new_tight_set
end KiwiLean.R420.Wall
