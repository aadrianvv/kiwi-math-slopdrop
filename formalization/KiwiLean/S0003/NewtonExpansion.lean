import KiwiLean.S0003.NewtonLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Uniform first-order control of Newton weights under a bounded
Lipschitz displacement. The scalar projection supplies a lower
bound on the displaced distance even near the diagonal. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal

lemma power_expansion {M ε : ℝ} (mp : 0 < M) (ep : 0 < ε) (p : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ q : ℝ, |q| ≤ M →
      0 < 1+δ*q ∧ (1+δ*q)^(-p) ≤ 1 - δ*p*q + δ*ε := by
  have H : HasDerivAt (fun x : ℝ => (1+x)^(-p)) (-p) 0 :=
    ((((hasDerivAt_id' (0:ℝ)).const_add 1).rpow_const
      (p := -p) (Or.inl (by norm_num))).congr_deriv (by simp))
  have J := H.isLittleO.def (div_pos ep mp)
  simp only [sub_zero,add_zero,one_rpow,smul_eq_mul,Real.norm_eq_abs] at J
  obtain ⟨r,rp,B⟩ := Metric.eventually_nhds_iff.mp
    (J.and (lt_mem_nhds (show (-1:ℝ)<0 by norm_num)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos rp mp))] with δ hp u
  intro q hq
  have dp : 0 < δ := hp
  have K : |δ*q| ≤ δ*M := by
    rw [abs_mul,abs_of_pos dp]
    exact mul_le_mul_of_nonneg_left hq dp.le
  obtain ⟨V,G⟩ := B (y := δ*q) (by
    rw [Real.dist_eq,sub_zero]
    exact K.trans_lt ((lt_div_iff₀ mp).mp u))
  have T := V.trans (mul_le_mul_of_nonneg_left K (div_pos ep mp).le)
  rw [show ε/M*(δ*M) = δ*ε by field_simp] at T
  have g : -1 < δ*q := G
  exact ⟨by linarith, by linarith [(le_abs_self _).trans T]⟩

variable {d : ℕ}

def shift (v : Space d → Space d) (δ : ℝ) (x : Space d) := x + δ • v x

def stretch (v : Space d → Space d) (x y : Space d) :=
  ⟪x-y,v x-v y⟫ / ‖x-y‖^2

lemma stretch_bound {v : Space d → Space d} {x y : Space d} {M : ℝ}
    (mn : 0 ≤ M) (h : ‖v x-v y‖ ≤ M*‖x-y‖) : |stretch v x y| ≤ M := by
  by_cases e : x = y
  · simpa [stretch,e] using mn
  have p := norm_sub_pos_iff.mpr e
  rw [stretch,abs_div,abs_of_pos (pow_pos p 2),div_le_iff₀ (pow_pos p 2)]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left h p.le).trans (le_of_eq (by ring)))

lemma shift_lower (v : Space d → Space d) (δ : ℝ) {x y : Space d} (e : x ≠ y) :
    (1+δ*stretch v x y)*‖x-y‖ ≤ ‖shift v δ x - shift v δ y‖ := by
  have p := norm_sub_pos_iff.mpr e
  apply le_of_mul_le_mul_left _ p
  apply le_trans (le_of_eq ?_) (real_inner_le_norm (x-y) _)
  rw [show shift v δ x - shift v δ y = x-y + δ • (v x-v y) by
    unfold shift;rw [smul_sub];abel,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_smul_right,stretch]
  field_simp

end Newton
end KiwiLean.S0003
