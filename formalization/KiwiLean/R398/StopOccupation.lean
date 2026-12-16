import KiwiLean.R398.StopTrace

/-!
# Summing (13) with (9)

At scale u = ε^10, the inverse-distance cost is u times the occupation
sum, and the remaining cost is ε^6 times the scaled block count. The
stopping error is then added to the telescoped drift.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Set Filter MeasureTheory Radial
open scoped Real Topology
noncomputable section

def mesh (ε : ℝ) : ℝ := ε^10
def budget (U : Set Site) : ℝ := 1 + Real.log (radius U)

def Block.work (B : Block) (ε : ℝ) : ℝ := by
  classical
  exact if B.Active then B.mass * mesh ε ^ 2 else 0

def Block.occupation (B : Block) (ε : ℝ) : ℝ := B.work ε / max B.start.angle (mesh ε)

def Block.price (B : Block) (ε : ℝ) : ℝ := B.occupation ε * mesh ε + B.work ε * ε ^ 6

theorem Block.work_nonneg (B : Block) (ε : ℝ) : 0 ≤ B.work ε := by
  rw [work]
  split
  · exact mul_nonneg B.mass_nonneg (sq_nonneg _)
  · exact le_rfl

theorem mesh_pos {ε : ℝ} (p : 0 < ε) : 0 < mesh ε := by unfold mesh;positivity

theorem budget_one {U : Set Site} (rp : 1 ≤ radius U) : 1 ≤ budget U :=
  le_add_of_nonneg_right (Real.log_nonneg rp)

structure Controlled {U : Set Site} (T : Trace U) (ε b K : ℝ) : Prop where
  count : (∑ i : T.Index, (T.block i).work ε) ≤ K * budget U
  occupation : (∑ i : T.Index, (T.block i).occupation ε) ≤ K * budget U
  drift : ∀ i : T.Index, ∀ s : ℂ, s.re = 1 →
    ‖(T.block i).delta (signal s)‖ ≤ K * size s ^ 4 * (T.block i).price ε
  capture : Captures U T.terminal ε (K * ε ^ (1/2:ℝ)) (K * ε ^ b)

namespace Controlled

variable {U : Set Site} {T : Trace U} {ε b K : ℝ} (H : Controlled T ε b K)

include H

theorem price_bound (rp : 1 ≤ radius U) (ep : 0 < ε) (small : ε ≤ 1) (kp : 0 < K) :
    (∑ i : T.Index, (T.block i).price ε) ≤ 2*K*budget U*ε^6 := by
  have m : mesh ε ≤ ε^6 := pow_le_pow_of_le_one ep.le small (by decide : 6 ≤ 10)
  have p := zero_lt_one.trans_le (budget_one rp)
  simp only [Block.price,Finset.sum_add_distrib,← Finset.sum_mul]
  have h := mul_le_mul H.occupation m (mesh_pos ep).le (mul_pos kp p).le
  linarith only [h,mul_le_mul_of_nonneg_right H.count (by positivity : 0 ≤ ε^6)]

theorem drift_bound (fin : U.Finite) (rp : 1 ≤ radius U) (ep : 0 < ε)
    (small : ε ≤ 1) (kp : 0 < K) {s : ℂ} (line : s.re = 1) :
    ‖(∫ ω, signal s (T.terminal ω) ∂siteLaw critical) - transform s‖ ≤
      size s ^ 4 * (2*K^2*budget U*ε^6) := by
  rw [← signal_initial,← T.telescope fin (signal s)]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => H.drift i s line)).trans
  rw [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (H.price_bound rp ep small kp)
    (by positivity : 0 ≤ K * size s ^ 4)
  linarith only [h]

theorem accuracy (fin : U.Finite) (rp : 1 ≤ radius U) (ep : 0 < ε)
    (small : ε ≤ 1) (kp : 0 < K) :
    Accurate U (2 * radius U ^ (-(1/2:ℝ)) +
      (K * ε^(1/2:ℝ) + 3*edgeConstant * ε^(1/3:ℝ)) + 2*K*ε^b +
      2*K^2*budget U*ε^6) := by
  intro s line
  have pos := zero_lt_one.trans_le rp
  have a := H.capture.compare fin pos T.terminal_local ep small (by positivity) line
  have v := H.drift_bound fin rp ep small kp line
  have h := (norm_sub_le_norm_sub_add_norm_sub (actual U s)
    (∫ ω, signal s (T.terminal ω) ∂siteLaw critical) (transform s)).trans (add_le_add a v)
  have big : 1 ≤ size s ^ 4 := one_le_pow₀ (size_one s)
  have sbig : ‖s‖ ≤ size s ^ 4 := (norm_le_size s).trans
    (le_self_pow₀ (size_one s) (by decide : (4:ℕ) ≠ 0))
  have ec := edgeConstant_pos
  have e := mul_le_mul_of_nonneg_right big
    (by positivity : 0 ≤ 2 * radius U ^ (-(1/2:ℝ)) + 2*K*ε^b)
  have f := mul_le_mul_of_nonneg_right sbig
    (by positivity : 0 ≤ K * ε^(1/2:ℝ) + 3*edgeConstant * ε^(1/3:ℝ))
  change _ ≤ size s^4 * _
  linarith only [h,e,f]

end Controlled

end
end KiwiLean.R398.Arm.Transform.Stop
