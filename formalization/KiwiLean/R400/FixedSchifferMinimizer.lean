import KiwiLean.R400.FixedSchifferStationarity
import KiwiLean.R400.FixedStationaryCriticalMinimizer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Distinct fixed-count minimizers are impossible given Schiffer feasibility

An exact active-weight vector with a critical zero of Q must have three
positive entries. One entry cannot balance, while two yield the actual
nonvanishing antipodal expression. The same three weights then feed
the checked unique-simple localization and the rounded analytic proof.
The only remaining geometric input for a normalized distinct minimizer
is `FeasibleCriticalMotion`; the no-critical branch is unconditional.
-/

namespace KiwiLean.R400.FixedSchifferMinimizer

open Set Metric Complex Filter
open scoped Topology
open FixedSchifferStationarity FixedStationarityFields
open FixedLocallyUnivalentMinimizer FixedMarkedFactorization
open FixedCriticalLocalization FixedCriticalWeightBridge
open FixedStationaryCriticalMinimizer FixedRoundedMinimizer
noncomputable section

private def extendWeight (z : Fin 3→ℂ) (w : Active z→ℝ) (i : Fin 3) : ℝ := by
  classical
  exact if h : ‖z i‖=1 then w ⟨i,h⟩ else 0

private theorem sum_extend {A : Type*} [AddCommMonoid A]
    (z : Fin 3→ℂ) (w : Active z→ℝ) (term : ℝ → Fin 3 → A)
    (zeroTerm : ∀ i, term 0 i=0) :
    ∑ i, term (extendWeight z w i) i = ∑ i : Active z, term (w i) i.1 := by
  classical
  have split := Fintype.sum_subtype_add_sum_subtype (fun i => ‖z i‖=1)
    (fun i => term (extendWeight z w i) i)
  have inactive : ∑ i : {i : Fin 3 // ‖z i‖≠1}, term (extendWeight z w i.1) i.1=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [show extendWeight z w i.1=0 by simp [extendWeight,i.property],zeroTerm]
  rw [inactive,add_zero] at split
  rw [← split]
  apply Finset.sum_congr rfl
  intro i _
  simp [extendWeight,i.property]

private theorem pair_incompatible {a b x : ℂ} {aw bw R : ℝ}
    (au : ‖a‖=1) (bu : ‖b‖=1) (ap : 0<aw) (bp : 0<bw)
    (mass : aw+bw=1) (moment : (aw:ℂ)*a+(bw:ℂ)*b=0)
    (radius : 39≤R) (xIn : ‖x‖≤R) (xa : x≠a) (xb : x≠b)
    {J : ℂ→ℂ}
    (shape : ∀ s, J s=(aw:ℂ)/(a*(a-s))+(bw:ℂ)/(b*(b-s)))
    (vanishes : J x-((R:ℂ)^4)⁻¹*J (x/(R:ℂ)^2)=0) : False := by
  let m : UnitMarks := ⟨a,b,a,au,bu,au⟩
  apply weightedQ_two_positive_ne_zero m ap bp mass moment radius xIn xa xb
  simpa only [weightedQ,weightedH,scaledArgument,m,ofReal_zero,zero_div,add_zero,← shape]
    using vanishes

private theorem singleton_incompatible {a : ℂ} {aw : ℝ}
    (au : ‖a‖=1) (ap : 0<aw) (moment : (aw:ℂ)*a=0) : False :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 ap.ne') (norm_pos_iff.mp (by rw [au]; norm_num)) moment

private theorem critical_forces_three_positive {a b c x : ℂ} {aw bw cw R : ℝ}
    (an : 0≤aw) (bn : 0≤bw) (cn : 0≤cw)
    (au : 0<aw → ‖a‖=1) (bu : 0<bw → ‖b‖=1) (cu : 0<cw → ‖c‖=1)
    (mass : aw+bw+cw=1) (moment : (aw:ℂ)*a+(bw:ℂ)*b+(cw:ℂ)*c=0)
    (radius : 39≤R) (xIn : ‖x‖≤R) (xa : x≠a) (xb : x≠b) (xc : x≠c)
    {J : ℂ→ℂ}
    (shape : ∀ s, J s=(aw:ℂ)/(a*(a-s))+(bw:ℂ)/(b*(b-s))+(cw:ℂ)/(c*(c-s)))
    (zero : J x-((R:ℂ)^4)⁻¹*J (x/(R:ℂ)^2)=0) :
    0<aw ∧ 0<bw ∧ 0<cw := by
  have ab (ap : 0<aw) (bp : 0<bw) (cz : cw=0) : False := by
    apply pair_incompatible (au ap) (bu bp) ap bp _ _ radius xIn xa xb _ zero
    · simpa [cz] using mass
    · simpa [cz] using moment
    · intro s
      simpa [cz] using shape s
  have ac (ap : 0<aw) (cp : 0<cw) (bz : bw=0) : False := by
    apply pair_incompatible (au ap) (cu cp) ap cp _ _ radius xIn xa xc _ zero
    · simpa [bz] using mass
    · simpa [bz] using moment
    · intro s
      simpa [bz] using shape s
  have bc (bp : 0<bw) (cp : 0<cw) (az : aw=0) : False := by
    apply pair_incompatible (bu bp) (cu cp) bp cp _ _ radius xIn xb xc _ zero
    · simpa [az] using mass
    · simpa [az] using moment
    · intro s
      simpa [az] using shape s
  by_cases ap : 0<aw
  · by_cases bp : 0<bw
    · by_cases cp : 0<cw
      · exact ⟨ap,bp,cp⟩
      · exact (ab ap bp (le_antisymm (not_lt.mp cp) cn)).elim
    · have bz : bw=0 := le_antisymm (not_lt.mp bp) bn
      by_cases cp : 0<cw
      · exact (ac ap cp bz).elim
      · have cz : cw=0 := le_antisymm (not_lt.mp cp) cn
        exact (singleton_incompatible (au ap) ap (by simpa [bz,cz] using moment)).elim
  · have az : aw=0 := le_antisymm (not_lt.mp ap) an
    by_cases bp : 0<bw
    · by_cases cp : 0<cw
      · exact (bc bp cp az).elim
      · have cz : cw=0 := le_antisymm (not_lt.mp cp) cn
        exact (singleton_incompatible (bu bp) bp (by simpa [az,cz] using moment)).elim
    · have bz : bw=0 := le_antisymm (not_lt.mp bp) bn
      have cp : 0<cw := by linarith
      exact (singleton_incompatible (cu cp) cp (by simpa [az,bz] using moment)).elim

/-- A single actual weight system for all the critical points is the
only stationary input needed by the checked critical exclusion. -/
def ActiveStationaryWeights (R : ℝ) (f : ℂ→ℂ) (z : Fin 3→ℂ) : Prop :=
  ∃ w : Active z→ℝ, (∀ i, 0≤w i) ∧ (∑ i, w i=1) ∧
    (∑ i : Active z, (w i:ℂ)*z i.1=0) ∧
    ∀ y∈ball (0:ℂ) R, deriv f y=0 →
      Q (fun i : Active z => z i.1) w R y=0 ∧
        (deriv (deriv f) y=0 → deriv (Q (fun i : Active z => z i.1) w R) y=0)

theorem no_critical_minimizer_of_active_stationarity
    {R : ℝ} {f : ℂ → ℂ} {a b c x : ℂ} (marks : MarkedData R f a b c)
    (xIn : x ∈ ball (0:ℂ) R) (xCrit : deriv f x=0)
    (weights : ActiveStationaryWeights R f (markTriple a b c)) : False := by
  classical
  let z := markTriple a b c
  obtain ⟨w,nonnegative,mass,moment,stationary⟩ := weights
  have z0 : z 0=a := rfl
  have z1 : z 1=b := rfl
  have z2 : z 2=c := rfl
  let e := extendWeight z w
  let activePoint : Active z → ℂ := fun i => z i.1
  have eNonnegative (i : Fin 3) : 0≤e i := by
    by_cases hi : ‖z i‖=1
    · simpa [e,extendWeight,hi] using nonnegative ⟨i,hi⟩
    · simp [e,extendWeight,hi]
  have eUnit (i : Fin 3) (he : 0<e i) : ‖z i‖=1 := by
    by_contra! hi
    have eq : e i=0 := by simp [e,extendWeight,hi]
    linarith
  have mass3 : e 0+e 1+e 2=1 := by
    have eq := sum_extend z w (fun r _ => r) (fun _ => rfl)
    simpa only [Fin.sum_univ_three,e] using eq.trans mass
  have balance : (e 0:ℂ)*a+(e 1:ℂ)*b+(e 2:ℂ)*c=0 := by
    have eq := sum_extend z w (fun r i => (r:ℂ)*z i) (by simp)
    simpa only [Fin.sum_univ_three,e,z0,z1,z2] using eq.trans moment
  let J := H activePoint w
  have shape (s : ℂ) : J s=(e 0:ℂ)/(a*(a-s))+(e 1:ℂ)/(b*(b-s))+(e 2:ℂ)/(c*(c-s)) := by
    have eq := sum_extend z w (fun r i => (r:ℂ)/(z i*(z i-s))) (by simp)
    simpa only [Fin.sum_univ_three,e,J,H,activePoint,z0,z1,z2] using eq.symm
  have xNorm : ‖x‖≤R := le_of_lt (by simpa only [mem_ball,dist_zero_right] using xIn)
  have xa : x≠a := fun eq => marks.simpleA (eq ▸ xCrit)
  have xb : x≠b := fun eq => marks.simpleB (eq ▸ xCrit)
  have xc : x≠c := fun eq => marks.simpleC (eq ▸ xCrit)
  obtain ⟨ap,bp,cp⟩ := critical_forces_three_positive
    (eNonnegative 0) (eNonnegative 1) (eNonnegative 2)
    (eUnit 0) (eUnit 1) (eUnit 2) mass3 balance marks.radius.le xNorm xa xb xc
    shape (stationary x xIn xCrit).1
  let m : UnitMarks := ⟨a,b,c,eUnit 0 ap,eUnit 1 bp,eUnit 2 cp⟩
  have transfer : Q activePoint w R = weightedQ m (e 0) (e 1) (e 2) R := by
    funext s
    change J s-((R:ℂ)^4)⁻¹*J (s/(R:ℂ)^2) = _
    simp only [shape,weightedQ,weightedH,scaledArgument,m]
  apply no_critical_minimizer_of_stationary_positive_triple m marks ap bp cp mass3 balance xIn xCrit
  intro s sIn sCrit
  rw [← transfer]
  exact stationary s sIn sCrit

theorem no_critical_minimizer_of_feasible_schiffer_motion
    {R : ℝ} {f : ℂ → ℂ} {a b c x : ℂ}
    (marks : MarkedData R f a b c) (minimum : NoBetterCompetitor R)
    (xIn : x ∈ ball (0:ℂ) R) (xCrit : deriv f x=0)
    (feasible : FeasibleCriticalMotion R f (markTriple a b c)) : False :=
  no_critical_minimizer_of_active_stationarity marks xIn xCrit
    (weights_of_feasible_critical_motion marks minimum feasible)

/-- The complete distinct-minimizer contradiction with the one clearly exposed
geometric input. This is not a proof of that input or of minimizer existence. -/
theorem no_distinct_minimizer_of_feasible_schiffer_motion
    {R : ℝ} {f : ℂ → ℂ} {a b c : ℂ} (marks : MarkedData R f a b c)
    (minimum : NoBetterCompetitor R) (feasible : FeasibleCriticalMotion R f (markTriple a b c)) :
    False := by
  by_cases noCritical : ∀ x ∈ ball (0:ℂ) R, deriv f x ≠ 0
  · exact no_locally_univalent_distinct_minimizer marks noCritical minimum
  · push Not at noCritical
    obtain ⟨x,xIn,xCrit⟩ := noCritical
    exact no_critical_minimizer_of_feasible_schiffer_motion marks minimum xIn xCrit feasible

end
end KiwiLean.R400.FixedSchifferMinimizer
