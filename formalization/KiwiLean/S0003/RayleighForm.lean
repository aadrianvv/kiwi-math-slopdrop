import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Variational comparison (2). The form domain carries the ambient
L² norm. The subspace consists of functions with zero trace on the
target, and the capacity uses unit trace and mean zero. These infima
need not be attained. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
namespace Rayleigh

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Form (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  V : ℝ
  g : ℝ
  vol : 0 < V
  gap : 0 < g
  one : F
  mean : F →ₗ[ℝ] ℝ
  normalized : mean one = 1
  energy : F → ℝ
  nn : ∀ f, 0 ≤ energy f
  hom : ∀ (c : ℝ) (f : F), energy (c • f) = c^2 * energy f
  shift : ∀ f, energy (one - f) = energy f
  lower : ∀ f, V * (mean f)^2 ≤ ‖f‖^2
  poincare : ∀ f, ‖f‖^2 ≤ V * (mean f)^2 + energy f / g

variable (Q : Form F) (K : Submodule ℝ F)

def capacity := sInf {y : ℝ | ∃ v, Q.one - v ∈ K ∧ Q.mean v = 0 ∧ Q.energy v = y}

def bottom := sInf {y : ℝ | ∃ f ∈ K, 0 < ‖f‖^2 ∧ Q.energy f / ‖f‖^2 = y}

def admissible : Prop := ∃ v, Q.one - v ∈ K ∧ Q.mean v = 0

lemma capacity_nonneg (h : admissible Q K) : 0 ≤ capacity Q K := by
  obtain ⟨v,hv,m⟩ := h
  refine le_csInf ⟨Q.energy v,v,hv,m,rfl⟩ ?_
  rintro _ ⟨w,_,_,rfl⟩
  exact Q.nn w

lemma capacity_test {f : F} (hf : f ∈ K) : capacity Q K * (Q.mean f)^2 ≤ Q.energy f := by
  by_cases hm : Q.mean f = 0
  · rw [hm,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact Q.nn f
  let v := Q.one - (Q.mean f)⁻¹ • f
  have hv : Q.one - v ∈ K := by
    rw [show Q.one - v = (Q.mean f)⁻¹ • f from sub_sub_cancel _ _]
    exact K.smul_mem _ hf
  have mv : Q.mean v = 0 := by
    unfold v
    rw [map_sub,map_smul,smul_eq_mul,Q.normalized,inv_mul_cancel₀ hm,sub_self]
  have B : capacity Q K ≤ Q.energy v := by
    refine csInf_le ⟨0,?_⟩ ⟨v,hv,mv,rfl⟩
    rintro _ ⟨w,_,_,rfl⟩
    exact Q.nn w
  unfold v at B
  rw [Q.shift,Q.hom,inv_pow,inv_mul_eq_div] at B
  exact (le_div_iff₀ (sq_pos_of_ne_zero hm)).mp B

lemma trial_norm {v : F} (mv : Q.mean v = 0) : Q.V ≤ ‖Q.one - v‖^2 := by
  have B := Q.lower (Q.one - v)
  rw [map_sub,Q.normalized,mv,sub_zero,one_pow,mul_one] at B
  exact B

lemma bottom_upper (h : admissible Q K) : bottom Q K ≤ capacity Q K / Q.V := by
  obtain ⟨v,hv,mv⟩ := h
  rw [le_div_iff₀ Q.vol]
  refine le_csInf ⟨Q.energy v,v,hv,mv,rfl⟩ ?_
  rintro _ ⟨w,hw,mw,rfl⟩
  have N := trial_norm Q mw
  have L : bottom Q K ≤ Q.energy (Q.one - w) / ‖Q.one - w‖^2 := by
    refine csInf_le ⟨0,?_⟩ ⟨Q.one-w,hw,Q.vol.trans_le N,rfl⟩
    rintro _ ⟨f,_,hp,rfl⟩
    exact div_nonneg (Q.nn f) hp.le
  rw [Q.shift] at L
  exact (le_div_iff₀ Q.vol).mp (L.trans (div_le_div_of_nonneg_left (Q.nn w) Q.vol N))

end Rayleigh
end KiwiLean.S0003
