import KiwiLean.R398.PeelBanks

/-!
# Sharp inverse-chart control on the rooms used for gluing

Elementary Schwarz on a disk automorphism suffices. A physical box
lying within a fifteenth of the clearance maps inside a disk of radius
one seventh of the remaining depth. No polygonal boundary estimate
is used.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Banks

open scoped ComplexConjugate

theorem mobius_denom {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ‖b-a‖ < ‖1-conj a*b‖ := by
  have cmp : ‖1-conj a*b‖^2 - ‖b-a‖^2 = (1-‖a‖^2)*(1-‖b‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),← sub_pos,cmp]
  exact mul_pos (sub_pos.mpr (by nlinarith only [ha,norm_nonneg a]))
    (sub_pos.mpr (by nlinarith only [hb,norm_nonneg b]))

theorem mobius_close {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (tiny : ‖(b-a)/(1-conj a*b)‖ ≤ 1/15) : dist b a ≤ (1-‖a‖)/7 := by
  have dp := (norm_nonneg _).trans_lt (mobius_denom ha hb)
  rw [norm_div,div_le_iff₀ dp] at tiny
  have eq : 1 - conj a*b = (1-conj a*a) - conj a*(b-a) := by ring
  have self : ‖1-conj a*a‖ = 1 - ‖a‖^2 := by
    rw [mul_comm (conj a),Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith only [ha,norm_nonneg a])]
  have cmp := norm_sub_le (1-conj a*a) (conj a*(b-a))
  rw [self,norm_mul,Complex.norm_conj,← eq] at cmp
  rw [dist_eq_norm]
  linarith only [tiny,cmp,mul_le_mul_of_nonneg_right ha.le (norm_nonneg (b-a)),sq_nonneg (1-‖a‖)]

theorem schwarz_close {p : ℂ → ℂ} {z : ℂ} {r : ℝ} (rp : 0 < r)
    (diff : DifferentiableOn ℂ p (ball z r)) (into : MapsTo p (ball z r) (ball 0 1))
    {w : ℂ} (close : dist w z ≤ r/15) :
    dist (p w) (p z) ≤ (1-‖p z‖)/7 := by
  let f := fun u => (p u-p z) / (1-conj (p z)*p u)
  have size (u : ℂ) (hu : u ∈ ball z r) : ‖p u‖ < 1 := by
    simpa only [mem_ball,dist_zero_right] using into hu
  have hz := size _ (mem_ball_self rp)
  have dp (u : ℂ) (hu : u ∈ ball z r) := mobius_denom hz (size u hu)
  have off (u : ℂ) (hu : u ∈ ball z r) : 1-conj (p z)*p u ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (dp u hu))
  have reg : DifferentiableOn ℂ f (ball z r) :=
    (diff.sub_const _).div ((diff.const_mul _).const_sub _) off
  have base : f z = 0 := by simp [f]
  have sub : MapsTo f (ball z r) (closedBall (f z) 1) := by
    intro u hu
    rw [mem_closedBall,base,dist_zero_right]
    unfold f
    rw [norm_div,div_le_one ((norm_nonneg _).trans_lt (dp u hu))]
    exact (dp u hu).le
  have hw : w ∈ ball z r := mem_ball.mpr (by linarith only [close,rp])
  have cmp := Complex.dist_le_div_mul_dist_of_mapsTo_ball reg sub hw
  rw [base,dist_zero_right] at cmp
  apply mobius_close hz (size w hw)
  exact cmp.trans (by rw [div_mul_eq_mul_div,div_le_iff₀ rp];linarith only [close])

end Banks
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
