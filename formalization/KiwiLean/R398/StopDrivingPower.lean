import KiwiLean.R398.StopDriveMotion

/-!
# Tip control gives the transform with a power error

The choice of a sufficiently large angular threshold K comes after the
absolute tip-moment constant A. All angular moments, occupation, block
counts, and the terminal clock bound are consequences.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Set Filter MeasureTheory Radial Real
open scoped Topology
noncomputable section

structure DrivingTrace {U : Set Site} (T : Trace U) (ε K A M b : ℝ) : Prop where
  start : ∀ i : T.Index, (T.block i).Active →
    (T.block i).start.clock ≤ log (radius U)/2
  drive : ∀ i : T.Index, (T.block i).Active → ∃ w, Driving (T.block i) ε K A w
  capture : Captures U T.terminal ε (M * ε ^ (1/2:ℝ)) (M * ε ^ b)

namespace DrivingTrace

variable {U : Set Site} {T : Trace U} {ε K A M b : ℝ} (H : DrivingTrace T ε K A M b)
include H

theorem clock (rp : 1 ≤ radius U) (ep : 0 < ε) (small : ε ≤ 1) (kp : 1 ≤ K)
    (thin : 2*K*mesh ε ≤ ε) (ω : Config) : (T.terminal ω).clock ≤ budget U := by
  have up := mesh_pos ep
  have u : 2*mesh ε ^ 2 ≤ 1 := by nlinarith
  have good (j : ℕ) (hj : j ≤ T.height) : (T.atTime j ω).clock ≤ budget U := by
    induction j with
    | zero =>
      rw [Trace.atTime,T.starts]
      exact initial.elapsed.trans (zero_le_one.trans (budget_one rp))
    | succ j ih =>
      by_cases same : T.atTime (j+1) ω = T.atTime j ω
      · rw [same]
        exact ih (by omega)
      let i : T.Index := (⟨j,hj⟩,T.label j ω)
      have mem : ω ∈ (T.block i).cell := rfl
      have active : (T.block i).Active := ⟨ω,mem,same⟩
      obtain ⟨w,drv⟩ := H.drive i active
      have a : (T.atTime j ω).clock ≤ log (radius U)/2 := H.start i active
      have d : (T.atTime (j+1) ω).clock - (T.atTime j ω).clock ≤ 2*mesh ε ^ 2 :=
        (drv.jump ω mem).tick
      unfold budget
      linarith only [a,d,u,log_nonneg rp]
  exact good _ le_rfl

theorem motionTrace (fin : U.Finite) (rp : 1 ≤ radius U) (ep : 0 < ε) (small : ε ≤ 1)
    (kp : 1 ≤ K) (ap : 0 ≤ A) (ak : A ≤ K) (thin : 2*K*mesh ε ≤ ε)
    (tiny : A*mesh ε ≤ 1/100) : MotionTrace T ε K (drivingD A) speedC M b := by
  refine ⟨H.clock rp ep small kp thin,?_,H.capture⟩
  intro i active
  obtain ⟨w,drv⟩ := H.drive i active
  exact drv.motion (T.testable fin i) ep small kp ap ak thin tiny

end DrivingTrace

def DrivingPower : Prop :=
  ∃ q b A M K₀ : ℝ, 0 < q ∧ 0 < b ∧ 0 ≤ A ∧ ∀ K : ℝ, K₀ ≤ K →
    ∃ R₀ : ℝ, ∀ U : Set Site, Domain U → R₀ ≤ radius U →
      ∃ T : Trace U, DrivingTrace T (radius U ^ (-q)) K A M b

theorem DrivingPower.motionPower (H : DrivingPower) : MotionPower := by
  obtain ⟨q,b,A,M,K₀,qp,bp,ap,witness⟩ := H
  let K := max K₀ (max 1 (max (50*A) (drivingD A / speedC)))
  have large : max 1 (max (50*A) (drivingD A / speedC)) ≤ K := le_max_right _ _
  obtain ⟨kp,k⟩ := max_le_iff.mp large
  obtain ⟨kA,kD⟩ := max_le_iff.mp k
  have absorb := (div_le_iff₀ speedC_pos).mp kD
  obtain ⟨R₀,start⟩ := witness K (le_max_left _ _)
  obtain ⟨S,hs⟩ := eventually_atTop.mp (mesh_small qp kp)
  refine ⟨q,b,K,drivingD A,speedC,M,max R₀ (max 1 S),qp,bp,kp,speedC_pos,
    ap.trans (drivingD_ge ap),by linarith only [absorb],?_⟩
  intro U dom big
  obtain ⟨r,big⟩ := max_le_iff.mp big
  obtain ⟨rp,enough⟩ := max_le_iff.mp big
  have p := zero_lt_one.trans_le rp
  have small := rpow_le_one_of_one_le_of_nonpos rp (by linarith : -q ≤ 0)
  have ep : 0 < radius U ^ (-q) := by positivity
  have tiny : A*mesh (radius U ^ (-q)) ≤ 1/100 := by
    linarith only [hs _ enough,small,mul_le_mul_of_nonneg_right kA (mesh_pos ep).le]
  obtain ⟨T,drive⟩ := start U dom r
  exact ⟨T,drive.motionTrace dom.1 rp ep small kp ap (by linarith) (hs _ enough) tiny⟩

theorem DrivingPower.transform_power (H : DrivingPower) : ∃ c : ℝ, 0 < c ∧ TransformPower c :=
  H.motionPower.transform_power

end
end KiwiLean.R398.Arm.Transform.Stop
