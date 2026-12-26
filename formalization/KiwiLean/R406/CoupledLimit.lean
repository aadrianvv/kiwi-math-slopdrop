import KiwiLean.R406.Coupled

/-! Transporting the folded identity to the limiting logarithms, both
on the central determination and across the logarithm cut. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling

lemma slide_exp (z : ℂ) (a : ℝ) :
    Complex.exp (slide a z) = Complex.exp z * rot a := by
  rw [slide,Complex.exp_add,rot]

lemma both_inside {z : ℂ} {a b : ℝ} (hz : z ∈ strip b)
    (ap : 0 ≤ a) (ab : a+b = π) :
    slide a z ∈ strip π ∧ slide (-a) z ∈ strip π :=
  ⟨slide_mem hz (by rw [abs_of_nonneg ap,ab]),slide_mem hz
    (by rw [abs_neg,abs_of_nonneg ap,ab])⟩

namespace Coupled
variable {a : ℝ} {n : ℕ} {g C A P Q : ℂ → ℂ} (J : Coupled a n g C A)
  {u : Filter ℝ} [NeBot u] (hu : u ≤ atTop)
  (tP : Tracks u (level g) g P) (tQ : Tracks u (level g) C Q)
include J

lemma middle (r : ℝ) (z : ℂ) :
    value C r (slide a z) * value C r (slide (-a) z) = A (value g r z)^2 := by
  simp only [value,slide_exp,←J.equation]
  congr 2 <;> ring

lemma outside (r : ℝ) (z : ℂ) :
    value C r (slide (gap a) z) * value C r (slide (-gap a) z) =
      A (value g r (slide π z))^2 := by
  have E : rot (gap a) = rot π * rot (-a) := by rw [←rot_add,gap,sub_eq_add_neg]
  have F : rot (-gap a) = rot π * rot a := by
    rw [rot_neg,E,map_mul,rot_pi,map_neg,map_one,←rot_neg,neg_neg]
  simp only [value,slide_exp,←J.equation,E,F]
  rw [mul_comm (C _)]
  congr 2 <;> ring

include hu tQ
lemma pair_limit {b : ℝ} {z : ℂ}
    (inside : slide b z ∈ strip π ∧ slide (-b) z ∈ strip π)
    {G : ℝ → ℂ} {s : ℝ}
    (eq : ∀ᶠ r in u, value C r (slide b z) * value C r (slide (-b) z) = G r ^ 2)
    (growth : Tendsto (fun r => log ‖G r‖ / level g r) u (𝓝 s)) :
    (twins Q b z).re = 2*s := by
  rw [twins,Complex.add_re]
  apply tendsto_nhds_unique ((tQ _ inside.1).add (tQ _ inside.2))
  apply (growth.const_mul 2).congr'
  filter_upwards [eq,(eventually_gt_atTop 0).filter_mono hu] with r h rp
  rw [←add_div,←log_mul (norm_ne_zero_iff.mpr (J.factor.nonzero rp inside.1))
    (norm_ne_zero_iff.mpr (J.factor.nonzero rp inside.2)),←norm_mul,h,norm_pow,log_pow]
  push_cast
  ring

lemma root_zero (roots : ∀ᶠ r : ℝ in u, g r = 0) : (twins Q (gap a) 0).re = 0 := by
  have E : ∀ᶠ r in u, value C r (slide (gap a) 0) * value C r (slide (-gap a) 0) =
      (1:ℂ)^2 := by
    filter_upwards [roots] with r hr
    rw [J.outside]
    simp [value,slide_exp,hr,J.drive.zero]
  have H := J.pair_limit hu tQ (both_inside (show (0:ℂ) ∈ strip a by simp [strip,J.angle.pos])
    J.angle.gap_pos.le (by unfold gap;ring)) (G := fun _ => 1) (s := 0)
    E (by simp)
  rwa [mul_zero] at H

include tP
lemma paired {b : ℝ} {z w : ℂ}
    (inside : slide b z ∈ strip π ∧ slide (-b) z ∈ strip π)
    (hw : w ∈ strip π) (nz : (P w).re ≠ 0)
    (eq : ∀ r, value C r (slide b z) * value C r (slide (-b) z) = A (value g r w)^2) :
    (twins Q b z).re = 2*n*max (P w).re 0 := by
  rw [mul_assoc]
  have T := J.drive.growth (J.main.level_big.mono_left hu)
    (((eventually_gt_atTop 0).filter_mono hu).mono (fun _ rp => J.main.nonzero rp hw))
    (tP w hw) nz
  exact J.pair_limit hu tQ inside (G := fun r => A (value g r w)) (Eventually.of_forall eq) T

lemma joined (S : Shape P) (T : Shape Q) : Join a (2*n) P Q := by
  have p := J.angle
  refine ⟨p,mul_pos (by norm_num) (Nat.cast_pos.mpr J.drive.pos),S,T,?_,?_,?_⟩
  · have H := tP 0 (by simp [strip,pi_pos])
    simp only [value,Complex.exp_zero,mul_one] at H
    exact tendsto_nhds_unique H (J.main.normalized.mono_left hu)
  · intro z hz nz
    exact J.paired hu tP tQ (both_inside hz p.pos.le (by unfold gap;ring))
      (strip_mono p.gap_lt.le hz) nz (fun r => J.middle r z)
  intro z hz nz
  exact J.paired hu tP tQ (both_inside hz.1 p.gap_pos.le (by unfold gap;ring))
    (lower_into p hz) nz (fun r => J.outside r z)

end Coupled
end Scaling
end KiwiLean.R406
