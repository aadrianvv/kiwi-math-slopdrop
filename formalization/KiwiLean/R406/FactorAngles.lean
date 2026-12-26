import KiwiLean.R406.FactorPhase
import KiwiLean.R406.FactorPositive

/-! The phase is strictly increasing and hits odd multiples of π exactly at zeros. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace PositiveProduct
variable {g : ℂ → ℂ} {E : ℕ → ℝ} (P : PositiveProduct g E) (h : Pentagon g)
include P h

omit h in
theorem angle_sub_mono : Monotone (fun t => angleSum E t - phase (t/E 0)) := by
  intro t u htu
  have S := phase_summable P.pos P.summable
  have D := (S u).sub (S t)
  have bd := D.le_tsum 0 (fun i _ => sub_nonneg.mpr (strictMono_phase.monotone
    (div_le_div_of_nonneg_right htu (P.pos i).le)))
  rw [(S u).tsum_sub (S t)] at bd
  dsimp only [angleSum]
  linarith

omit h in
theorem angle_strict : StrictMono (angleSum E) := by
  intro t u l
  have a := P.angle_sub_mono l.le
  dsimp only at a
  linarith [strictMono_phase (div_lt_div_of_pos_right l (P.pos 0))]

theorem root_angle {t : ℝ} (ht : 0 ≤ t) :
    g t = 0 ↔ Complex.exp (↑(angleSum E t) * Complex.I) = -1 := by
  constructor
  · intro gz
    have e : g (conj ω * t) = 1 := by
      rw [h.one_iff]; left; rwa [←mul_assoc,ω_mul_conj,one_mul]
    have a := P.rotated h t
    rw [e,norm_one,Complex.ofReal_one,neg_one_mul] at a
    exact neg_eq_iff_eq_neg.mp a.symm
  · intro e
    apply (P.lower_positive_iff h ht).mp
    refine ⟨_,norm_pos_iff.mpr (P.lower_ne h t),?_⟩
    exact (P.rotated h t).trans (by rw [e,mul_neg_one,neg_neg])

end PositiveProduct
end KiwiLean.R406
