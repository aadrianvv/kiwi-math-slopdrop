import KiwiLean.R404.GateRoutingLower
import KiwiLean.R404.GateFanCurves

/-! A critical lower bound with four assigned gates, from the
single-hexagon bounds and the unmarked critical disk estimates.
The construction is uniform in the lattice radius. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set Filter ArmMenger

theorem square_routing : routingProblem := by
  intro C cp
  let D := 1024*C
  refine ⟨D,5000*D+1,by dsimp [D]; omega,?_⟩
  filter_upwards [eventually_ge_atTop (64*D)] with R big b u _grid existsSeed W low high
  let h := R/D
  let m := R/C
  have dp : 1 ≤ D := by dsimp [D]; omega
  have rp : 2 ≤ R := by omega
  have hp : 64 ≤ h := (Nat.le_div_iff_mul_le dp).mpr big
  have hd : D*h ≤ R := Nat.mul_div_le R D
  have mr : m ≤ R := Nat.div_le_self R C
  have split : 1024*h ≤ m := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < C)).mpr
    rw [mul_right_comm]
    exact hd
  obtain ⟨ω,⟨S⟩⟩ := existsSeed
  obtain ⟨P⟩ := seed_curves S rp mr
  apply P.routing low (by omega) (by omega)
  have near : R ≤ 2*(D*h) := by
    have := Nat.mod_add_div R D
    have := Nat.mod_lt R dp
    have := Nat.le_mul_of_pos_right D (show 0<h by omega)
    dsimp [h] at *
    omega
  have short : h ≤ 64*(h/32) := by omega
  have stop := Nat.mul_le_mul_left D short
  rw [← mul_assoc,mul_comm D 64,mul_assoc 64 D (h/32)] at stop
  change 5*W ≤ R + 5000*D*(h/32)
  rw [mul_assoc]
  omega

theorem critical_lower {d : ℝ}
    (prices : CriticalPrices)
    (dp : 0 < d) (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d) :
    CriticalLower :=
  critical_lower_of_routing prices dp sharp square_routing

theorem gate_of_signed_comparison {d ε : ℝ}
    (prices : CriticalPrices)
    (dp : 0 < d) (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (cap : SignedComparison ε) : GateLower ε :=
  gate_of_signed (critical_lower prices dp sharp) cap

#print axioms square_routing
#print axioms critical_lower
#print axioms gate_of_signed_comparison
end KiwiLean.R404.Triangular.Nolin.Gates
