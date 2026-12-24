import KiwiLean.R404.PivotalScales

/-! # Initial constants in the angular comparison

The lower constant depends on the bounded pinning cost and the upper
constant on the largest radius under consideration. Only the latter
will be enlarged when making a comparison on all large domains. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

def seed (N q : ℝ) := pinCost (2*N) (aperture N q) / 2

theorem seed_pos (N q : ℝ) : 0 < seed N q := half_pos (pinCost_pos _ _)

variable {N q δ : ℝ} {Q : Quad}

theorem lower_cap (marked : MarkedQuad Q) (one : 1 ≤ radius Q.sites)
    (small : decay δ Q * factor δ ≤ 1) : barrier δ (-1) Q ≤ 2 := by
  have u := mass_le_one (marked_apart marked) zero_le_one
  have v := mul_le_mul_of_nonneg_right small (mass_pos 1 Q.offsets).le
  have pos : 0 < decay δ Q := exp_pos _
  have bound : testWeight δ (-1*decay δ Q) Q.offsets ≤ 2 := by
    unfold testWeight correction
    linarith only [v,u,pos,mul_pos pos (mass_pos (1/2) Q.offsets)]
  have cap : decay (5/4) Q ≤ 1 := by
    rw [decay_eq (radius_pos marked)]
    exact rpow_le_one_of_one_le_of_nonpos one (by norm_num)
  exact (mul_le_mul_of_nonneg_left bound (show 0 ≤ decay (5/4) Q from (exp_pos _).le)).trans (by linarith only [cap])

theorem Start.lower_window (start : Start N q δ) (qp : 0 < q) (marked : MarkedQuad Q)
    (big : N ≤ radius Q.sites) (small : radius Q.sites ≤ 2*N) :
    seed N q * barrier δ (-1) Q ≤ price Q := by
  rcases le_or_gt (barrier δ (-1) Q) 0 with nonpos|pos
  · exact (mul_nonpos_of_nonneg_of_nonpos (seed_pos _ _).le nonpos).trans measureReal_nonneg
  have bound := lower_cap marked (start.one.trans big) (start.size_at big)
  refine (mul_le_mul_of_nonneg_left bound (seed_pos _ _).le).trans ?_
  rw [seed,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact start.pinned qp marked big small pos

theorem Start.lower_narrow (start : Start N q δ) (marked : MarkedQuad Q)
    (big : N ≤ radius Q.sites) (narrow : ¬separated q Q) :
    seed N q * barrier δ (-1) Q ≤ price Q := by
  have nonpos := le_of_not_gt (fun pos => narrow (start.positive_separated marked big pos))
  exact (mul_nonpos_of_nonneg_of_nonpos (seed_pos _ _).le nonpos).trans measureReal_nonneg

theorem Start.floor (start : Start N q δ) (dp : 0 < δ) (big : N ≤ radius Q.sites) :
    radius Q.sites ^ (-(5/4+δ)) ≤ barrier δ 1 Q := by
  have rp := zero_lt_one.trans_le (start.one.trans big)
  have f := upper_floor dp (show 0 ≤ decay δ Q from (exp_pos _).le)
    (start.size_at big) Q.offsets
  rw [barrier,testWeight,one_mul,neg_add,rpow_add rp,← decay_eq rp,← decay_eq rp]
  exact mul_le_mul_of_nonneg_left f (exp_pos _).le

theorem Start.upper_trivial (start : Start N q δ) (dp : 0 < δ) (big : N ≤ radius Q.sites)
    {C u : ℝ} (top : radius Q.sites ≤ C) (le : C^(5/4+δ) ≤ u) :
    price Q ≤ u * barrier δ 1 Q := by
  have rp := zero_lt_one.trans_le (start.one.trans big)
  have up : radius Q.sites ^ (5/4+δ) ≤ u :=
    (rpow_le_rpow rp.le top (by positivity)).trans le
  have cmp := mul_le_mul up (start.floor dp big) (by positivity)
    (le_trans (by positivity) up)
  rw [← rpow_add rp,add_neg_cancel,rpow_zero] at cmp
  exact measureReal_le_one.trans cmp

#print axioms Start.lower_window
#print axioms Start.upper_trivial
end KiwiLean.R404.Triangular.PivotalAngle
