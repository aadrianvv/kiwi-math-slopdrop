import KiwiLean.R398.StopOccupation
import KiwiLean.R398.MesoscopicRate

/-!
# From stopped histories to the transform and the mesoscopic test

The exponent b of the exceptional-set probability need not be explicit.
Taking ε = R^(-q), all errors fit the power min(1/2,q/3,q b). The
logarithmic cost of the blocks uses just one of six spare powers of ε.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Set Filter MeasureTheory Radial Real
open scoped Topology
noncomputable section

def HistoryPower : Prop :=
  ∃ q b K R₀ : ℝ, 0 < q ∧ 0 < b ∧ 0 < K ∧
    ∀ U : Set Site, Domain U → R₀ ≤ radius U →
      ∃ T : Trace U, Controlled T (radius U ^ (-q)) b K

def rate (q b : ℝ) : ℝ := min (1/2) (min (q/3) (q*b))

theorem rate_pos {q b : ℝ} (qp : 0 < q) (bp : 0 < b) : 0 < rate q b := by
  unfold rate
  positivity

theorem absorb_log {R q : ℝ} (rp : 1 ≤ R) (qp : 0 < q) :
    (1+log R) * R^(-q) ≤ 1 + 1/q := by
  have pos := zero_lt_one.trans_le rp
  have a : 1 ≤ R^q := one_le_rpow rp qp.le
  have h := log_le_sub_one_of_pos (by positivity : 0 < R^q)
  rw [log_rpow pos] at h
  rw [rpow_neg pos.le,← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < R^q)]
  field_simp
  nlinarith only [h,a,qp]

theorem power_bound {R q b : ℝ} (rp : 1 ≤ R) (qp : 0 < q) :
    R ^ (-(1/2:ℝ)) ≤ R ^ (-rate q b) ∧
    (R ^ (-q)) ^ (1/2:ℝ) ≤ R ^ (-rate q b) ∧
    (R ^ (-q)) ^ (1/3:ℝ) ≤ R ^ (-rate q b) ∧
    (R ^ (-q)) ^ b ≤ R ^ (-rate q b) ∧
    (1 + log R) * (R ^ (-q)) ^ 6 ≤ (1+1/q) * R ^ (-rate q b) := by
  have pos := zero_lt_one.trans_le rp
  have a : rate q b ≤ 1/2 := min_le_left _ _
  have u : rate q b ≤ q/3 := (min_le_right _ _).trans (min_le_left _ _)
  have v : rate q b ≤ q*b := (min_le_right _ _).trans (min_le_right _ _)
  rw [← rpow_mul pos.le,← rpow_mul pos.le,← rpow_mul pos.le]
  refine ⟨rpow_le_rpow_of_exponent_le rp (by linarith),
    rpow_le_rpow_of_exponent_le rp (by linarith),
    rpow_le_rpow_of_exponent_le rp (by linarith),
    rpow_le_rpow_of_exponent_le rp (by linarith),?_⟩
  have small : R^(-q) ≤ 1 := rpow_le_one_of_one_le_of_nonpos rp (by linarith)
  have le : (R^(-q))^5 ≤ R ^ (-rate q b) :=
    (pow_le_of_le_one (by positivity : 0 ≤ R^(-q)) small (by decide : (5:ℕ) ≠ 0)).trans
      (rpow_le_rpow_of_exponent_le rp (by linarith))
  rw [pow_succ',← mul_assoc]
  exact mul_le_mul (absorb_log rp qp) le (by positivity) (by positivity)

theorem HistoryPower.transform_power (H : HistoryPower) :
    ∃ c : ℝ, 0 < c ∧ TransformPower c := by
  obtain ⟨q,b,K,R₀,qp,bp,kp,trace⟩ := H
  have ec := edgeConstant_pos
  refine ⟨rate q b,rate_pos qp bp,2+K+3*edgeConstant+2*K+2*K^2*(1+1/q),max 1 R₀,
    by positivity,?_⟩
  intro U dom large
  obtain ⟨rp,start⟩ := max_le_iff.mp large
  obtain ⟨T,ctl⟩ := trace U dom start
  have pos := zero_lt_one.trans_le rp
  have est := ctl.accuracy dom.1 rp (by positivity)
    (rpow_le_one_of_one_le_of_nonpos rp (by linarith)) kp
  obtain ⟨a,u,v,w,c⟩ := power_bound (b := b) rp qp
  intro s line
  apply (est s line).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold budget
  linarith only [a,mul_le_mul_of_nonneg_left u kp.le,mul_le_mul_of_nonneg_left v ec.le,
    mul_le_mul_of_nonneg_left w kp.le,mul_le_mul_of_nonneg_left c (sq_nonneg K)]

theorem HistoryPower.tests (H : HistoryPower) :
    ∃ (h : ℝ → ℝ) (k γ η K R₀ : ℝ),
      Window h ∧ 0 < k ∧ 0 < γ ∧ γ < 1 ∧ 0 < η ∧ 0 < K ∧
      ∀ (R : ℝ) (U : Set Site), R₀ ≤ R → Domain U → R/3 ≤ radius U → radius U ≤ 3*R →
        |testMass h U (meso γ R) / (k * (meso γ R) ^ armExponent) - 1| ≤ K * R ^ (-η) := by
  obtain ⟨_,cp,power⟩ := H.transform_power
  exact tests_of_transform cp power

end
end KiwiLean.R398.Arm.Transform.Stop
