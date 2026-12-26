import KiwiLean.R406.SpectralTilt

/-! A lower bound on the central pair gives a quadratic upper bound
on the entire defect multiplier along a ray in the fivefold orbit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace SpectralData

private lemma estimate {A B D P Q T U : ℝ}
    (ap : 0 < A) (ab : A ≤ B) (bd : B ≤ D) (pn : 0 ≤ P)
    (pa : P*A ≤ 2*D) (qb : Q*B ≤ 2*B) (ta : T*A ≤ 2*D)
    (e : U*(D*B) ≤ Q*P+1+T) : U*(A*B) ≤ 7 := by
  have bp := ap.trans_le ab
  have dp := bp.trans_le bd
  have q : Q ≤ 2 := (mul_le_mul_iff_left₀ bp).mp qb
  have pq := mul_le_mul q pa (mul_nonneg pn ap.le) (by norm_num)
  apply (mul_le_mul_iff_left₀ dp).mp
  linarith [mul_le_mul_of_nonneg_right e ap.le]

variable {f C U : ℂ → ℂ} (S : SpectralData α (π/5) f C)
include S

lemma defect_tilted
    (e : ∀ z, defect C z = U z * (f (rot (2*α)*z) * f (rot (-(2*α))*z)))
    (lower : ∃ c : ℝ, 0<c ∧ ∀ x : ℝ, 0≤x → c ≤ Real.exp (2*x) *
      (‖f (rot (π/5) * ↑(Real.exp x))‖ * ‖f (rot (3*π/5) * ↑(Real.exp x))‖)) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 1 ≤ r → ‖U (rot (π/5)*↑r)‖ ≤ B*r^2 := by
  obtain ⟨c,p,H⟩ := lower
  refine ⟨7/c,by positivity,fun r h => ?_⟩
  have rp := zero_lt_one.trans_le h
  have L := H (log r) (log_nonneg h)
  rw [two_mul,exp_add,exp_log rp,←sq] at L
  let z := rot (π/5)*↑r
  let A := ‖f z‖
  let B := ‖f (rot (3*π/5)*↑r)‖
  have ap : 0 < A := by
    by_contra! q
    have d := le_antisymm q (norm_nonneg _)
    change c ≤ r^2*(A*B) at L
    rw [d,zero_mul,mul_zero] at L
    exact p.not_ge L
  obtain ⟨_,_,u,ab,bd⟩ := S.tilted r rp.le
  obtain ⟨ta,qb,pa⟩ := S.transfer_orbit r rp.le
  have V : ‖U z‖*(A*B) ≤ 7 := by
    apply estimate ap ab bd (norm_nonneg _) pa qb ta
    have J := congrArg norm (e z)
    rw [norm_mul,norm_mul] at J
    unfold z at J ⊢
    rw [u] at J
    rw [←J]
    apply (norm_sub_le ..).trans
    apply add_le_add _ le_rfl
    apply (norm_sub_le ..).trans
    rw [norm_mul,norm_one]
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  have J := mul_le_mul_of_nonneg_left L (norm_nonneg (U z))
  change c ≤ r^2*(A*B) at L
  change ‖U z‖*c ≤ ‖U z‖*(r^2*(A*B)) at J
  change ‖U z‖*c ≤ 7*r^2
  linarith [mul_le_mul_of_nonneg_right V (sq_nonneg r)]

end SpectralData
end KiwiLean.R406
