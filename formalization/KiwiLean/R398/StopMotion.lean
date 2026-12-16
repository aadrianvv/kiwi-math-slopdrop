import KiwiLean.R398.StopOccOuter

/-!
# Telescoping the reflecting potential: (9) and the real reduction

The expected occupation bound is a consequence, not a hypothesis,
of the clock speed and the angular moment estimates.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Set Filter MeasureTheory Radial Real
open scoped Topology
noncomputable section

def occK (K D c : ℝ) := (2*π + toll K D c * (1/c)) / reward K c

theorem Trace.occupation {U : Set Site} (T : Trace U) (fin : U.Finite) (rp : 1 ≤ radius U)
    {ε K D c : ℝ} (ep : 0 < ε) (small : ε ≤ 1) (kp : 1 ≤ K) (cp : 0 < c)
    (dp : 0 ≤ D) (thin : Stop.width ε K ≤ 1) (absorb : D ≤ c*K)
    (bound : ∀ ω, (T.terminal ω).clock ≤ budget U)
    (mom : ∀ i : T.Index, (T.block i).Active → Motion (T.block i) ε K D c) :
    (∑ i : T.Index, (T.block i).occupation ε) ≤ occK K D c * budget U := by
  have step (i : T.Index) : reward K c * (T.block i).occupation ε ≤
      (T.block i).delta (psi (Stop.width ε K)) + toll K D c * (T.block i).work ε := by
    by_cases active : (T.block i).Active
    · exact (mom i active).increase (T.testable fin i) active ep small kp cp dp thin absorb
    · rw [Block.delta_inactive (T.cell_measurable fin i) active,
        Block.occupation,Block.work,ite_eq_right active,zero_div,mul_zero,mul_zero,add_zero]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at sum
  have w := width_pos ep kp
  have cap := T.sum_bound fin (psi_initial w) (fun ω => psi_bound w (T.terminal ω))
  have count := T.count fin (ε := ε) cp bound (fun i active => (mom i active).tick)
  have f := mul_le_mul_of_nonneg_left count (toll_pos kp cp dp).le
  rw [occK,div_mul_eq_mul_div,le_div_iff₀ (reward_pos kp cp)]
  linarith only [sum,cap,f,mul_le_mul_of_nonneg_left (budget_one rp)
    (by positivity : 0 ≤ 2*π)]

structure MotionTrace {U : Set Site} (T : Trace U) (ε K D c M b : ℝ) : Prop where
  bound : ∀ ω, (T.terminal ω).clock ≤ budget U
  motion : ∀ i : T.Index, (T.block i).Active → Motion (T.block i) ε K D c
  capture : Captures U T.terminal ε (M * ε ^ (1/2:ℝ)) (M * ε ^ b)

theorem MotionTrace.realTrace {U : Set Site} {T : Trace U} {ε K D c M b : ℝ}
    (H : MotionTrace T ε K D c M b) (fin : U.Finite) (rp : 1 ≤ radius U)
    (ep : 0 < ε) (small : ε ≤ 1) (kp : 1 ≤ K) (cp : 0 < c) (dp : 0 ≤ D)
    (thin : Stop.width ε K ≤ 1) (absorb : D ≤ c*K) :
    RealTrace T ε K D c (max M (occK K D c)) b := by
  have bn := zero_lt_one.trans_le (budget_one rp)
  exact ⟨H.bound,fun i a => (H.motion i a).tick,fun i a => (H.motion i a).toMoments,
    (T.occupation fin rp ep small kp cp dp thin absorb H.bound H.motion).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) bn.le),
    H.capture.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

def MotionPower : Prop :=
  ∃ q b K D c M R₀ : ℝ, 0 < q ∧ 0 < b ∧ 1 ≤ K ∧ 0 < c ∧ 0 ≤ D ∧ D ≤ c*K ∧
    ∀ U : Set Site, Domain U → R₀ ≤ radius U →
      ∃ T : Trace U, MotionTrace T (radius U ^ (-q)) K D c M b

theorem MotionPower.realPower (H : MotionPower) : RealPower := by
  obtain ⟨q,b,K,D,c,M,R₀,qp,bp,kp,cp,dp,absorb,witness⟩ := H
  obtain ⟨S,hs⟩ := eventually_atTop.mp (mesh_small qp (by linarith : 1 ≤ 2*K))
  refine ⟨q,b,K,D,c,max M (occK K D c),max R₀ (max 1 S),qp,bp,kp,cp,?_⟩
  intro U dom large
  obtain ⟨start,rest⟩ := max_le_iff.mp large
  obtain ⟨rp,enough⟩ := max_le_iff.mp rest
  have p := zero_lt_one.trans_le rp
  have small := rpow_le_one_of_one_le_of_nonpos rp (by linarith : -q ≤ 0)
  have thin : width (radius U ^ (-q)) K ≤ 1 := by
    unfold width
    linarith only [hs _ enough,small]
  obtain ⟨T,real⟩ := witness U dom start
  exact ⟨T,real.realTrace dom.1 rp (by positivity) small kp cp dp thin absorb⟩

theorem MotionPower.transform_power (H : MotionPower) : ∃ c : ℝ, 0 < c ∧ TransformPower c :=
  H.realPower.transform_power

end
end KiwiLean.R398.Arm.Transform.Stop
