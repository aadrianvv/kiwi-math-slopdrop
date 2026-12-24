import KiwiLean.R404.MixImprove

/-! # A persistent discrepancy increases by a fixed amount farther inside -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open GPSLocal GPSMarks Real
variable {s r b t n m : ℕ} {S : Set Site} {E F : Set Config} {ε : ℝ}

theorem amplify {N : ℕ} {K L : ℝ} (H : Rates K N) (lp : 1 ≤ L) (five : FiveOrder L)
    (charts : DomainCharts) (ep : 0 < ε) :
    ∃ (θ : ℝ) (M A : ℕ), 0 < θ ∧ 1 ≤ A ∧ ∀ {s r t : ℕ}, M ≤ r → s < r → A*r < t →
      ∀ {E : Set Config}, Remote (A*r) E → ε ≤ bias s t E →
      ∃ V : Set Config, Remote r V ∧ bias s t E + θ ≤ bias s t V := by
  let d := ε/8
  have dp : 0 < d := by unfold d;positivity
  obtain ⟨c,cp,bridge⟩ := positive_bridge H charts (half_pos ep)
  let δ := min (min 1 d) (d*c/4)
  have pos : 0 < δ := by unfold δ;positivity
  have d1 : δ ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have small : δ ≤ d := (min_le_left ..).trans (min_le_right ..)
  have tiny : δ ≤ d*c/4 := min_le_right ..
  obtain ⟨B,bp,good⟩ := approx_gap H lp five pos
  obtain ⟨P,fromP⟩ := eventually_atTop.mp bridge
  refine ⟨d*c/2,P+N,32*B,by positivity,by omega,?_⟩
  intro s r t mr sr rt E e val
  rw [mul_assoc] at rt e
  have rb : r ≤ B*r := Nat.le_mul_of_pos_left _ bp
  have nt : N ≤ t := by omega
  have rt' : B*r < t := by omega
  have a := good (by omega : 0 < r) rt' nt
  have b := good sr rt' nt
  let V := opt s r (B*r) t d
  have rem : Remote r E := e.mono (by omega)
  have score : ε/2 ≤ law 0 t V := by
    have low := opt_lower a b rem dp.le d1
    change _ ≤ law 0 t V + _ + _ at low
    have h : d = ε/8 := rfl
    linarith only [low,val,small,h]
  have miss : ε/2 ≤ law s t Eᶜ := by
    rw [law_compl _ e.meas (H.positive nt (by omega))]
    unfold bias at val
    linarith only [val,law_le 0 t E,ep]
  have seen : ReadsColors (boxAround 0 (B*r)) V :=
    fun {_ _} h => opt_reads _ _ _ _ _ (h.mono sdiff_subset)
  have joint' := fromP (B*r) (by omega) s t (by omega) rt seen e.compl score miss
  refine ⟨opt s r (B*r) t 0,opt_remote ..,?_⟩
  have earn := opt_gain a b rem dp.le
  change _ + d * law 0 t (V ∩ Eᶜ) - _ ≤ _ at earn
  linarith only [earn,tiny,mul_le_mul_of_nonneg_left joint' dp.le]

theorem amplified {θ : ℝ} {M A : ℕ} (p : 0 < θ) (ap : 1 ≤ A)
    (step : ∀ {s r t : ℕ}, M ≤ r → s < r → A*r < t →
      ∀ {E : Set Config}, Remote (A*r) E → ε ≤ bias s t E →
      ∃ V : Set Config, Remote r V ∧ bias s t E + θ ≤ bias s t V)
    (k : ℕ) (mr : M ≤ r) (sr : s < r) (rt : A^k*r < t) (e : Remote (A^k*r) E)
    (val : ε ≤ bias s t E) :
    ∃ V : Set Config, Remote r V ∧ bias s t E + k*θ ≤ bias s t V := by
  induction k generalizing E with
  | zero =>
    simp only [pow_zero,one_mul] at e
    exact ⟨E,e,by simp⟩
  | succ k ih =>
    rw [pow_succ',mul_assoc] at rt e
    have rr : r ≤ A^k*r := Nat.le_mul_of_pos_left _ (pow_pos ap _)
    have rt' : A^k*r < t := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ap) rt
    obtain ⟨W,local',gain⟩ := step (mr.trans rr) (sr.trans_le rr) rt e val
    obtain ⟨V,rem,bd⟩ := ih rt' local' (by linarith only [p,val,gain])
    exact ⟨V,rem,by rw [Nat.cast_succ];linarith only [gain,bd]⟩

#print axioms amplify
#print axioms amplified
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
