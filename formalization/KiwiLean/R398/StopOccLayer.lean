import KiwiLean.R398.StopRampMean

/-!
# Occupation cost in the reflecting layer

There is no reflection local-time hypothesis. It suffices that the
mean angular step is bounded below and that it has nontrivial second
moment. These one-sided data follow from the tip moments and (4).
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Set Filter MeasureTheory Radial Real
open scoped Topology
noncomputable section

def width (ε K : ℝ) := 4*K*mesh ε
def reward (K c : ℝ) := c/(16*K)
def toll (K D c : ℝ) := K^2 + 16*D + 4*reward K c

structure Motion (B : Block) (ε K D c : ℝ) : Prop extends Moments B ε K D where
  tick : c * mesh ε ^ 2 * B.mass ≤ B.time
  floor : B.start.angle ≤ 2*K*mesh ε → -(D * mesh ε ^ 3 * B.mass) ≤ B.speed
  bounce : B.start.angle ≤ 2*K*mesh ε → c * mesh ε ^ 2 * B.mass ≤ B.energy

theorem width_pos {ε K : ℝ} (ep : 0 < ε) (kp : 1 ≤ K) : 0 < width ε K := by
  have p := zero_lt_one.trans_le kp
  have q := mesh_pos ep
  unfold width
  positivity

theorem reward_pos {K c : ℝ} (kp : 1 ≤ K) (cp : 0 < c) : 0 < reward K c := by
  have p := zero_lt_one.trans_le kp
  unfold reward
  positivity

theorem toll_pos {K D c : ℝ} (kp : 1 ≤ K) (cp : 0 < c) (dp : 0 ≤ D) : 0 < toll K D c := by
  have p := reward_pos kp cp
  unfold toll
  positivity

theorem Block.charge_le {B : Block} (active : B.Active) {ε : ℝ} (ep : 0 < ε) :
    B.occupation ε ≤ mesh ε * B.mass := by
  have p := mesh_pos ep
  have m := B.mass_nonneg
  rw [occupation,work,ite_eq_left active,
    div_le_iff₀ (lt_max_of_lt_right p : 0 < max B.start.angle (mesh ε))]
  linarith only [mul_le_mul_of_nonneg_left (le_max_right B.start.angle (mesh ε))
    (mul_nonneg p.le m)]

theorem Motion.layer_reward {B : Block} {ε K D c : ℝ} (m : Motion B ε K D c)
    (active : B.Active) (ep : 0 < ε) (kp : 1 ≤ K) (cp : 0 < c)
    (thin : width ε K ≤ 1) (near : B.start.angle ≤ 2*K*mesh ε) :
    reward K c * B.occupation ε ≤ curve (width ε K) * B.energy := by
  have u := mesh_pos ep
  have p := zero_lt_one.trans_le kp
  have w := width_pos ep kp
  have e := B.mass_nonneg
  have r := reward_pos kp cp
  have co := curve_lower w thin
  have cpos : 0 ≤ curve (width ε K) := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg (show 0 < 4*width ε K by positivity) h]
  apply (mul_le_mul_of_nonneg_left (Block.charge_le active ep) r.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (m.bounce near) cpos)
  rw [reward,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have scale : 1 ≤ 16*K*mesh ε*curve (width ε K) := by
    rw [show 16*K*mesh ε = 4*width ε K by unfold width;ring]
    exact co
  linarith only [mul_le_mul_of_nonneg_right scale
    (by positivity : 0 ≤ c * mesh ε * B.mass)]

theorem Motion.layer_increase {B : Block} {ε K D c : ℝ} (m : Motion B ε K D c)
    (test : B.Testable) (active : B.Active) (ep : 0 < ε) (small : ε ≤ 1)
    (kp : 1 ≤ K) (cp : 0 < c) (dp : 0 ≤ D) (thin : width ε K ≤ 1)
    (near : B.start.angle ≤ 2*K*mesh ε) :
    reward K c * B.occupation ε ≤ B.delta (psi (width ε K)) + D * B.work ε := by
  have p := zero_lt_one.trans_le kp
  have u := mesh_pos ep
  have e := B.mass_nonneg
  have w := width_pos ep kp
  have start : B.start.angle ≤ width ε K := by unfold width;nlinarith
  have last (ω : Config) (mem : ω ∈ B.cell) : (B.next ω).angle ≤ width ε K := by
    have a := (abs_le.mp (m.jump ω mem).angle).2
    unfold dx at a
    unfold width
    nlinarith
  obtain ⟨l,r⟩ := slope_sign w thin B.start.range.1 (by linarith [two_le_pi])
  have cut : mesh ε ^ 3 ≤ mesh ε ^ 2 :=
    pow_le_pow_of_le_one u.le (pow_le_one₀ ep.le small) (by decide)
  have f := mul_le_mul_of_nonneg_left (m.floor near) l
  have t := mul_le_mul r cut (pow_nonneg u.le 3) zero_le_one
  have s := mul_le_mul_of_nonneg_right t (mul_nonneg dp e)
  rw [test.gain start last,Block.work,ite_eq_left active]
  linarith only [f,s,m.layer_reward active ep kp cp thin near]

end
end KiwiLean.R398.Arm.Transform.Stop
