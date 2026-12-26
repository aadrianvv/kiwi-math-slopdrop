import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.FieldSimp

/-! Divide out positive real zeros one at a time. Repeated zeros are kept with multiplicity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

structure PositiveRoots where
  f : ℂ → ℂ
  entire : Differentiable ℂ f
  ray : ∀ z, f z = 0 → ∃ x : ℝ, 0 < x ∧ z = x
  many : Set.Infinite {z | f z = 0}

namespace PositiveRoots
variable (G : PositiveRoots)

theorem origin : G.f 0 ≠ 0 := by
  intro h
  obtain ⟨x,hx,e⟩ := G.ray 0 h
  exact ofReal_ne_zero.mpr hx.ne' e.symm

theorem first_exists : ∃ a : ℝ, 0 < a ∧ G.f a = 0 ∧ ∀ z, G.f z = 0 → a ≤ ‖z‖ := by
  obtain ⟨w,hw⟩ := G.many.nonempty
  have hc := (isCompact_closedBall (0:ℂ) ‖w‖).inter_right
    (isClosed_eq G.entire.continuous (continuous_const (y := (0:ℂ))))
  obtain ⟨v,⟨-,hv⟩,hmin⟩ := hc.exists_isMinOn
    ⟨w,mem_closedBall_zero_iff.mpr le_rfl,hw⟩ continuous_norm.continuousOn
  obtain ⟨a,ha,rfl⟩ := G.ray v hv
  refine ⟨a,ha,hv,fun z hz => ?_⟩
  have small : ∀ y, ‖y‖ ≤ ‖w‖ → G.f y = 0 → a ≤ ‖y‖ := by
    intro y hy he
    simpa [Real.norm_eq_abs,abs_of_pos ha] using hmin
      (show y ∈ _ from ⟨mem_closedBall_zero_iff.mpr hy,he⟩)
  rcases le_total ‖z‖ ‖w‖ with h|h
  · exact small z h hz
  · exact (small w le_rfl hw).trans h

def first : ℝ := G.first_exists.choose
theorem pos : 0 < G.first := G.first_exists.choose_spec.1
theorem root : G.f G.first = 0 := G.first_exists.choose_spec.2.1
theorem lower (z : ℂ) (h : G.f z = 0) : G.first ≤ ‖z‖ := G.first_exists.choose_spec.2.2 z h

def residual (z : ℂ) : ℂ := -(G.first:ℂ) * dslope G.f (G.first:ℂ) z

theorem factor (z : ℂ) : G.f z = (1 - z / G.first) * G.residual z := by
  have h := sub_smul_dslope G.f (G.first:ℂ) z
  rw [G.root,sub_zero,smul_eq_mul] at h
  refine h.symm.trans ?_
  unfold residual
  rw [←mul_assoc]
  congr 1
  field_simp [ofReal_ne_zero.mpr G.pos.ne']
  ring

def step : PositiveRoots where
  f := G.residual
  entire := by
    have d := (differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ 𝓝 (G.first:ℂ))).2
      G.entire.differentiableOn
    exact differentiableOn_univ.mp d |>.const_mul _
  ray := by
    intro z h
    apply G.ray
    rw [G.factor z,h,mul_zero]
  many := by
    apply (G.many.sdiff (finite_singleton (G.first:ℂ))).mono
    intro z hz
    have ne : 1 - z / (G.first:ℂ) ≠ 0 := by
      intro eq
      have := (div_eq_iff (ofReal_ne_zero.mpr G.pos.ne')).mp (sub_eq_zero.mp eq).symm
      exact hz.2 (by simpa using this)
    have h : G.f z = 0 := hz.1
    rw [G.factor z] at h
    exact (mul_eq_zero.mp h).resolve_left ne

theorem step_zero (z : ℂ) (h : G.step.f z = 0) : G.f z = 0 := by
  rw [G.factor z, show G.residual z = 0 from h,mul_zero]

theorem le_step : G.first ≤ G.step.first := by
  simpa [Real.norm_eq_abs,abs_of_pos G.step.pos] using G.lower _ (G.step_zero _ G.step.root)

def tail (n : ℕ) : PositiveRoots := step^[n] G

theorem tail_succ (n : ℕ) : G.tail (n+1) = (G.tail n).step :=
  Function.iterate_succ_apply' step n G

def roots (n : ℕ) := (G.tail n).first

theorem roots_pos (n : ℕ) : 0 < G.roots n := (G.tail n).pos
theorem roots_mono : Monotone G.roots := by
  apply monotone_nat_of_le_succ
  intro n
  unfold roots
  rw [tail_succ]
  exact (G.tail n).le_step

theorem tail_product (n : ℕ) (z : ℂ) :
    G.f z = (∏ i ∈ Finset.range n, (1 - z / G.roots i)) * (G.tail n).f z := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_assoc, tail_succ]
    exact ih.trans (congrArg (fun t => (∏ i ∈ Finset.range n, (1 - z / G.roots i)) * t)
      ((G.tail n).factor z))

theorem tail_origin (n : ℕ) : (G.tail n).f 0 = G.f 0 := by
  simpa using (G.tail_product n 0).symm

end PositiveRoots
end KiwiLean.R406
