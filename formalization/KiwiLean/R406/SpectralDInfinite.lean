import KiwiLean.R406.SpectralDReal

/-! The second transfer function has infinitely many zeros. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace SpectralData
variable {a δ : ℝ} {f C : ℂ → ℂ} (S : SpectralData a δ f C)
include S

lemma d_origin : D a C 0 ≠ 0 := by simpa using S.d_omit 0 le_rfl

lemma d_minimal : MinimalType (D a C) := by
  apply MinimalType.of_bound S.d_origin
  intro ε ep
  obtain ⟨M,_,H⟩ := S.minimal (ε/2) (by positivity)
  let A := ‖C 0‖*exp M
  refine ⟨A*A+1,by unfold A;positivity,fun z => ?_⟩
  have B (b : ℝ) : ‖C (rot b*z)‖ ≤ A*exp (ε/2*‖z‖) := by
    simpa only [A,norm_mul,norm_rot,one_mul,exp_add,mul_assoc] using H (rot b*z)
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_one,add_mul,one_mul]
  apply add_le_add _ (one_le_exp (by positivity))
  apply (mul_le_mul (B _) (B _) (norm_nonneg _) (by unfold A;positivity)).trans_eq
  rw [mul_mul_mul_comm,←exp_add]
  ring_nf

lemma d_many : Set.Infinite {z | D a C z = 0} := by
  intro fin
  obtain ⟨n,K,kp,H⟩ :=
    (MinimalType.test fin S.d_minimal S.d_entire S.d_origin (fun _ q => q)).2
  obtain ⟨B,bp,L⟩ := S.c_power (n+1)
  obtain ⟨x,hx,p,h⟩ := (H.and ((eventually_ge_atTop (1:ℝ)).and
    (eventually_gt_atTop ((K+1)/B)))).exists
  have xp := zero_lt_one.trans_le p
  have u := S.c_angle (b := -a) (by rw [cos_neg];exact S.c_acute.le) xp.le
  have Q : ‖C (rot a*↑x)‖ ≤ ‖D a C x‖+1 := by
    have R : C (rot (-a)*↑x) * C (rot a*↑x) = D a C x + 1 := by unfold D; ring
    apply (le_mul_of_one_le_left (norm_nonneg _) u.le).trans
    rw [←norm_mul,R]
    simpa using norm_add_le (D a C x) (1:ℂ)
  have W := mul_lt_mul_of_pos_right ((div_lt_iff₀ bp).mp h) (pow_pos xp n)
  have T := (L x xp.le).trans Q
  rw [pow_succ] at T
  linarith [one_le_pow₀ (n := n) p]

end SpectralData
end KiwiLean.R406
