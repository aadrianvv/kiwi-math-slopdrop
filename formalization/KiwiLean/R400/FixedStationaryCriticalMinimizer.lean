import KiwiLean.R400.FixedRoundedMinimizer
import KiwiLean.R400.FixedCriticalWithMajorant

/-!
# Actual critical minimizer exclusion from the exact stationarity outputs

For a positive balanced triple the actual Q has one simple nonpole
zero. If all critical points satisfy Q=0, and a multiple critical
point additionally satisfies Q'=0, an actual critical point forces
the exact unique-simple bounded critical alternative. Use the now
proved density estimates for its actual L and prove its signed
residues on the same factorization. The only geometric input here
is the genuine stationarity output of the allowed pole variations.
-/

namespace KiwiLean.R400.FixedStationaryCriticalMinimizer

open Metric Complex
open FixedMarkedFactorization FixedMarkedResidueDerivation FixedMajorantFromBoundary
open FixedCriticalLocalization FixedCriticalWeightBridge FixedCriticalWithMajorant
open FixedRoundedMinimizer
noncomputable section

private theorem critical_not_a_pole {R : ℝ} {f : ℂ → ℂ} {m : UnitMarks}
    (marks : MarkedData R f m.a m.b m.c) {z : ℂ} (isCritical : deriv f z=0) :
    m.cubic z ≠ 0 := by
  have za : z≠m.a := fun e => marks.simpleA (e ▸ isCritical)
  have zb : z≠m.b := fun e => marks.simpleB (e ▸ isCritical)
  have zc : z≠m.c := fun e => marks.simpleC (e ▸ isCritical)
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr za) (sub_ne_zero.mpr zb)) (sub_ne_zero.mpr zc)

theorem criticalData_of_stationarity (m : UnitMarks) {aw bw cw R : ℝ} {x : ℂ} {f : ℂ → ℂ}
    (marks : MarkedData R f m.a m.b m.c) (ap : 0<aw) (bp : 0<bw) (cp : 0<cw)
    (mass : aw+bw+cw=1) (balance : (aw:ℂ)*m.a+(bw:ℂ)*m.b+(cw:ℂ)*m.c=0)
    (xIn : x ∈ ball (0:ℂ) R) (xCrit : deriv f x=0)
    (stationary : ∀ z ∈ ball (0:ℂ) R, deriv f z=0 →
      weightedQ m aw bw cw R z=0 ∧ (deriv (deriv f) z=0 → deriv (weightedQ m aw bw cw R) z=0)) :
    CriticalData true R f x := by
  have shape := centerSum_lt_one_of_positive_balance m ap bp cp marks.ab marks.ac marks.bc balance
  have rd := marks.radius.le
  obtain ⟨z, zSpec, unique⟩ := weightedQ_existsUnique_zero m mass balance shape rd
  have xNorm : ‖x‖<R := by simpa only [mem_ball,dist_zero_right] using xIn
  have xNoPole := critical_not_a_pole marks xCrit
  have xs := stationary x xIn xCrit
  have xSpec := weightedQ_localization_and_simple m mass balance shape.le rd xNorm xNoPole xs.1
  have xEqual := unique x ⟨xNorm,xNoPole,xs.1⟩
  refine ⟨fun _ => xSpec.1.le, ?_,fun _ h => xSpec.2.2.2 (xs.2 h)⟩
  intro u hu
  constructor
  · intro uc
    have uNorm : ‖u‖<R := by simpa only [mem_ball,dist_zero_right] using hu
    have uEq := unique u ⟨uNorm,critical_not_a_pole marks uc,(stationary u hu uc).1⟩
    exact ⟨rfl,uEq.trans xEqual.symm⟩
  · rintro ⟨_,rfl⟩
    exact xCrit

/-- There is no critical point in a tagged marked minimizer with the
exact three-positive-weight stationarity. All real and complex
estimates of §3–§4 are proved, including the rounded substitute
for Hempel–Jenkins. -/
theorem no_critical_minimizer_of_stationary_positive_triple
    (m : UnitMarks) {aw bw cw R : ℝ} {x : ℂ} {f : ℂ → ℂ}
    (marks : MarkedData R f m.a m.b m.c)
    (ap : 0<aw) (bp : 0<bw) (cp : 0<cw)
    (mass : aw+bw+cw=1) (balance : (aw:ℂ)*m.a+(bw:ℂ)*m.b+(cw:ℂ)*m.c=0)
    (xIn : x ∈ ball (0:ℂ) R) (xCrit : deriv f x=0)
    (stationary : ∀ z ∈ ball (0:ℂ) R, deriv f z=0 →
      weightedQ m aw bw cw R z=0 ∧ (deriv (deriv f) z=0 → deriv (weightedQ m aw bw cw R) z=0)) :
    False := by
  have crit := criticalData_of_stationarity m marks ap bp cp mass balance xIn xCrit stationary
  obtain ⟨p,L,η,pEq,la,boundary,majorant⟩ := majorant7_of_proved_density marks crit
  have eq : p=x := pEq rfl
  subst p
  have residues := signed_residues_of_boundary_factorization marks la boundary.factorization5
  have xNorm : ‖x‖<R := by simpa only [mem_ball,dist_zero_right] using xIn
  have resB : Complex.exp (L m.b)*(m.b-x)=(m.b-m.a)*(m.b-m.c) := by
    rw [mul_comm (Complex.exp (L m.b)) (m.b-x)]
    exact residues.atB
  have resC : Complex.exp (L m.c)*(m.c-x)=(m.c-m.a)*(m.c-m.b) := by
    rw [mul_comm (Complex.exp (L m.c)) (m.c-x)]
    exact residues.atC
  exact no_critical_of_stationarity_and_majorant7 m ap bp cp marks.ab marks.ac marks.bc
    mass balance marks.radius.le xNorm (critical_not_a_pole marks xCrit)
    (stationary x xIn xCrit).1 (by simpa only [ite_true] using majorant) resB resC

end
end KiwiLean.R400.FixedStationaryCriticalMinimizer
