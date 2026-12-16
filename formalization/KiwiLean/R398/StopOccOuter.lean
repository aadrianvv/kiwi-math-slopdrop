import KiwiLean.R398.StopOccMiddle

/-!
# Occupation cost away from zero

The sign of the principal drift agrees with the sign of the slope.
The error costs O(u²) even at the opposite end because u = ε^10.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Set Filter MeasureTheory Radial Real
open scoped Topology
noncomputable section

theorem slope_cot {h x : ℝ} (p : 0 < h) (small : h ≤ 1) (hx : x ∈ Icc (0:ℝ) (2*π)) :
    |slope h x| ≤ 1 ∧ 0 ≤ slope h x * cot (x/2) := by
  have a := hx.1
  have b := hx.2
  have sn := sin_nonneg_of_mem_Icc (show x/2 ∈ Icc (0:ℝ) π from ⟨by linarith,by linarith⟩)
  rw [cot_eq_cos_div_sin]
  rcases le_total x π with le|ge
  · obtain ⟨l,r⟩ := slope_sign p small a le
    have cp := cos_nonneg_of_mem_Icc (show x/2 ∈ Icc (-(π/2)) (π/2)
      from ⟨by linarith,by linarith⟩)
    exact ⟨by rwa [abs_of_nonneg l],mul_nonneg l (div_nonneg cp sn)⟩
  · obtain ⟨l,r⟩ := slope_large small ge b
    have cp := cos_nonpos_of_pi_div_two_le_of_le (show π/2 ≤ x/2 from by linarith)
      (by linarith)
    exact ⟨by rw [abs_of_nonpos r];linarith,mul_nonneg_of_nonpos_of_nonpos r
      (div_nonpos_of_nonpos_of_nonneg cp sn)⟩

theorem Motion.outer_error {B : Block} {ε K D c : ℝ} (m : Motion B ε K D c)
    (active : B.Active) (ep : 0 < ε) (small : ε ≤ 1) (dp : 0 ≤ D)
    (far : 2*K*mesh ε ≤ B.start.angle) (hi : 1/4 ≤ B.start.angle) :
    |B.error| ≤ 16*D * B.work ε := by
  have b : ε/4 ≤ distEnd B.start.angle := le_min (by linarith) (by linarith [m.gap])
  have d : 0 < distEnd B.start.angle := lt_of_lt_of_le (by positivity) b
  have e : mesh ε ≤ 16 * distEnd B.start.angle^2 := by
    have h : mesh ε ≤ ε^2 := pow_le_pow_of_le_one ep.le small (by decide)
    linarith only [h,pow_le_pow_left₀ (by positivity) b 2]
  have u := mesh_pos ep
  have mp := B.mass_nonneg
  have f : |B.error| * distEnd B.start.angle^2 ≤ D * mesh ε^3 * B.mass := m.first far
  rw [Block.work,ite_eq_left active]
  apply le_of_mul_le_mul_right _ (pow_pos d 2)
  linarith only [f,mul_le_mul_of_nonneg_left e
    (by positivity : 0 ≤ D * mesh ε^2 * B.mass)]

theorem Motion.outer_increase {B : Block} {ε K D c : ℝ} (m : Motion B ε K D c)
    (test : B.Testable) (active : B.Active) (ep : 0 < ε) (small : ε ≤ 1)
    (kp : 1 ≤ K) (cp : 0 < c) (dp : 0 ≤ D) (thin : width ε K ≤ 1)
    (far : 2*K*mesh ε ≤ B.start.angle) (hi : 1/4 ≤ B.start.angle) :
    reward K c * B.occupation ε ≤ B.delta (psi (width ε K)) + toll K D c * B.work ε := by
  have w := width_pos ep kp
  obtain ⟨a,b⟩ := slope_cot w thin B.start.range
  have err := m.outer_error active ep small dp far hi
  have h := (mul_le_of_le_one_left (abs_nonneg B.error) a).trans err
  rw [← abs_mul,test.center] at h
  have low := (abs_le.mp h).1
  have sn := mul_nonneg b (test.time_nonneg m.toMoments)
  have e : B.energy ≤ K^2 * B.work ε := by
    rw [Block.work,ite_eq_left active]
    linarith only [test.energy_bound m.toMoments]
  have unit : 1/4 ≤ max B.start.angle (mesh ε) := le_max_of_le_left hi
  have occ : B.occupation ε ≤ 4 * B.work ε := by
    rw [Block.occupation,div_le_iff₀ (lt_of_lt_of_le (by norm_num) unit)]
    linarith only [mul_le_mul_of_nonneg_left unit (B.work_nonneg ε)]
  unfold toll
  linarith only [test.increase w,low,sn,e,mul_le_mul_of_nonneg_left occ (reward_pos kp cp).le]

theorem Motion.increase {B : Block} {ε K D c : ℝ} (m : Motion B ε K D c)
    (test : B.Testable) (active : B.Active) (ep : 0 < ε) (small : ε ≤ 1)
    (kp : 1 ≤ K) (cp : 0 < c) (dp : 0 ≤ D) (thin : width ε K ≤ 1) (absorb : D ≤ c*K) :
    reward K c * B.occupation ε ≤ B.delta (psi (width ε K)) + toll K D c * B.work ε := by
  have p := reward_pos kp cp
  rcases le_total B.start.angle (2*K*mesh ε) with near|far
  · apply (m.layer_increase test active ep small kp cp dp thin near).trans
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (show D ≤ toll K D c by unfold toll;nlinarith) (B.work_nonneg ε)) _
  rcases le_total B.start.angle (1/4) with low|hi
  · apply (m.mid_increase test active ep kp cp absorb far low).trans
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (show K^2 ≤ toll K D c by unfold toll;linarith) (B.work_nonneg ε)) _
  exact m.outer_increase test active ep small kp cp dp thin far hi

end
end KiwiLean.R398.Arm.Transform.Stop
