import KiwiLean.R404.BlockExterior
import KiwiLean.R404.GateScaleResponse
import KiwiLean.R404.ExteriorPrice

/-! # The gate comparison from critical inputs alone

Sum the inward gluing estimate over the selected zone. The positive
exterior sum supplies a lower bound for the actual square derivative
at every small physical scale inside the board. Logarithmic integration
and boundedly many gate extensions give the result up to first failure. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm Pivotal RectPivotal ArmMenger
open scoped Classical

private theorem zone_square (p : Icc (0:ℝ) 1) {r d : ℕ} (safe : d < r) :
    ∑ z ∈ zone r d, rectPivotalProbability p (4*r) (4*r) z ≤ squareCost p (4*r) := by
  let X := Finset.Icc (0:ℤ) (4*(r:ℤ))
  let board := X ×ˢ X
  have mem (x : Site) : x ∈ board ↔ x ∈ axisRectangle 0 0 (4*r) (4*r) := by
    simp [board,X,axisRectangle]
    change (0≤x.1 ∧ x.1≤4*(r:ℤ)) ∧ 0≤x.2 ∧ x.2≤4*(r:ℤ) ↔
      (0≤x.1 ∧ 0≤x.2) ∧ x.1≤4*(r:ℤ) ∧ x.2≤4*(r:ℤ)
    tauto
  have sub : zone r d ⊆ board := by
    intro x h
    simp only [zone,board,X,Finset.mem_product,Finset.mem_Icc] at h ⊢
    omega
  let : Fintype (axisRectangle 0 0 (4*r) (4*r)) := (axisRectangle_finite 0 0 (4*r) (4*r)).fintype
  rw [squareCost_eq]
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => measureReal_nonneg)).trans_eq
    (Finset.sum_subtype board mem (rectPivotalProbability p (4*r) (4*r)))

variable {D : ℝ → Set Site} {B d M H ε : ℝ}

theorem scale_response (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (dp : 0 < d) (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) d)
    (env : CriticalEnvelope M H) (ep : 0 < ε) (eh : ε < 1/2) : ScaleResponse ε := by
  obtain ⟨k,L,kp,lp,a,b,ap,bp,good⟩ := exterior_sum_lower disks papers env ep eh
  obtain ⟨e,c,pe,cp,law⟩ := exterior_price disks papers dp sharp env kp
  refine ⟨L,c*a,min b e,lp,mul_pos cp ap,lt_min bp pe,?_⟩
  filter_upwards [good,law,eventually_gt_atTop 0] with t blocks price tp r big p pc guard dose
  obtain ⟨u,safe,lower⟩ := blocks r big p pc guard (dose.trans (min_le_left _ _))
  have one (z : Site) (hz : z ∈ zone r u) :
      c * (siteLaw p).real (exterior (4*r) z (16*t) (t/(4*k))) ≤
        rectPivotalProbability p (4*r) (4*r) z * (t:ℝ)^(5/4:ℝ) :=
    price (4*r) z (zone_deep hz (by omega : u + (16*t+3*t) < r)).1 p pc
      (dose.trans (min_le_right _ _))
  have sum := Finset.sum_le_sum one
  rw [← Finset.mul_sum,← Finset.sum_mul] at sum
  have pos : 0 < (t:ℝ) := Nat.cast_pos.mpr tp
  have power : (t:ℝ)^(3/4:ℝ)*(t:ℝ)^(5/4:ℝ) = (t:ℝ)^2 := by
    rw [← Real.rpow_add pos]
    norm_num
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos pos (5/4:ℝ))
  calc
    _ = c * (a*(t:ℝ)^2) := by rw [mul_assoc, power,mul_assoc]
    _ ≤ c * exteriorSum p r t u k := mul_le_mul_of_nonneg_left lower cp.le
    _ ≤ _ := sum.trans (mul_le_mul_of_nonneg_right (zone_square p (by omega)) (by positivity))

theorem gate_from_critical_arms (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (dp : 0 < d) (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) d)
    (env : CriticalEnvelope M H) (ep : 0 < ε) (eh : ε < 1/2) : GateLower ε :=
  gate_of_square ep eh (local_lower disks papers dp sharp env)
    (square_of_response ep (scale_response disks papers dp sharp env ep eh))

#print axioms scale_response
#print axioms gate_from_critical_arms
end KiwiLean.R404.Triangular.Nolin.Gates
