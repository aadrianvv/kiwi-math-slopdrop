import KiwiLean.R406.NormalDisk

/-! A real-part bound at an arbitrary point of a disk controls the
center, by recentering on a smaller disk. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric

namespace Transfer

def switch (v z : ℂ) := (v-z)/(1-conj v*z)

lemma switch_ball {v z : ℂ} (hv : ‖v‖ < 1) (hz : z ∈ ball (0:ℂ) 1) :
    1-conj v*z ≠ 0 ∧ switch v z ∈ ball (0:ℂ) 1 := by
  have K : ‖v-z‖ < ‖1-conj v*z‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    have A := pow_lt_one₀ (norm_nonneg _) hv (by decide : 2 ≠ 0)
    have B := pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz) (by decide : 2 ≠ 0)
    have H := mul_pos (sub_pos.mpr A) (sub_pos.mpr B)
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.one_re,Complex.one_im] at H ⊢
    linarith
  have P := (norm_nonneg _).trans_lt K
  exact ⟨norm_pos_iff.mp P,by rwa [mem_ball_zero_iff,switch,norm_div,div_lt_one P]⟩

lemma centered_bound {f : ℂ → ℂ} {v : ℂ} {K R : ℝ} (kp : 0 < K)
    (rp : 0 < R) (vr : ‖v‖ < R) (D : DifferentiableOn ℂ f (ball 0 R))
    (B : ∀ z ∈ ball (0:ℂ) R, (f z).re ≤ K) (H : -K ≤ (f v).re) :
    -(K + 2*(2*K)*(‖v‖/R)/(1-‖v‖/R)) ≤ (f 0).re := by
  let c := v / R
  have E : ‖c‖ = ‖v‖ / R := by rw [show c = v / R from rfl,norm_div,Complex.norm_real,
    norm_eq_abs,abs_of_pos rp]
  have C : ‖c‖ < 1 := E.trans_lt ((div_lt_one rp).mpr vr)
  let G (z : ℂ) := R * switch c z
  have m : MapsTo G (ball 0 1) (ball 0 R) := by
    intro z hz
    unfold G
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,norm_eq_abs,abs_of_pos rp]
    exact mul_lt_of_lt_one_right rp (mem_ball_zero_iff.mp (switch_ball C hz).2)
  have dg : DifferentiableOn ℂ G (ball 0 1) :=
    (((differentiableOn_const _).sub differentiableOn_id).div
      ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id))
      (fun z hz => (switch_ball C hz).1)).const_mul _
  have g0 : G 0 = v := by simp [G,switch,c,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr rp.ne')]
  have gv : G c = 0 := by simp [G,switch]
  let F (z : ℂ) := f (G z) - f v
  have bounds : MapsTo F (ball 0 1) {w : ℂ | w.re ≤ 2*K} := by
    intro z hz
    change (F z).re ≤ 2*K
    rw [show F z = f (G z) - f v from rfl,Complex.sub_re]
    linarith [B _ (m hz)]
  have L := Complex.borelCaratheodory_zero (by positivity : 0 < 2*K)
    ((D.comp dg m).sub_const (f v)) bounds one_pos (mem_ball_zero_iff.mpr C)
    (by simp [g0])
  change ‖F c‖ ≤ _ at L
  have J := (neg_le_abs (F c).re).trans ((Complex.abs_re_le_norm _).trans L)
  rw [E,show F c = f (G c) - f v from rfl,gv,Complex.sub_re] at J
  linarith

end Transfer
end KiwiLean.R406
