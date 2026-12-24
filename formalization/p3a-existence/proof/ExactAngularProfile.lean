import AngularLowerAnchor
import ExactLogEnvelope
import RadialMeanExtraction
import PrimitiveRootAverages

namespace KiwiLean.P3a
open Polynomial Filter
open scoped BigOperators Topology

abbrev TorsionAngle := {ζ : ℂ // ∃ n : ℕ, 0<n ∧ ζ^n=1}

def torsionAngleOne : TorsionAngle := ⟨1,1,Nat.one_pos,one_pow _⟩

def torsionAnglePow (ζ : TorsionAngle) (k : ℕ) : TorsionAngle :=
  ⟨ζ.val^k, by
    obtain ⟨n,hn,he⟩ := ζ.2
    exact ⟨n,hn,by rw [←pow_mul,Nat.mul_comm, pow_mul,he,one_pow]⟩⟩

theorem torsionAngle_norm (ζ : TorsionAngle) : ‖ζ.val‖=1 := by
  obtain ⟨n,hn,he⟩ := ζ.2
  exact Complex.norm_eq_one_of_pow_eq_one he hn.ne'

theorem torsionAngle_not_nontorsion (ζ : TorsionAngle) : ¬IsNontorsionPoint ζ.val := by
  obtain ⟨n,hn,he⟩ := ζ.2
  exact fun h => h.2 n hn he

set_option maxHeartbeats 1500000 in
/-- A single bounded radial profile on the torsion angles of the actual
zero-free quotient. Its exact equations constrain every order, not
just the roots of the reduced numerator. -/
theorem exists_normalized_angular_profile {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0<w i) (A : Set ℕ) (hA : 0 ∈ A)
    (N C : ℕ) (hc : 0<C) (hcount : ∀ n ≥ N, repCount w A n = C)
    (U R : ℤ[X]) (H : ℂ → ℂ) (hU0 : U.coeff 0=1) (hR0 : R.coeff 0=1)
    (hH : ∀ z, ‖z‖<1 → AnalyticAt ℂ H z ∧ H z≠0 ∧
      evalAbsSeries (characteristicSeries A) z = U.eval₂ (algebraMap ℤ ℂ) z*H z ∧
      (1-z)*(∏ i,H (z^w i)) = R.eval₂ (algebraMap ℤ ℂ) z)
    (hUt : ∀ z, ¬IsNontorsionPoint z → U.eval₂ (algebraMap ℤ ℂ) z ≠ 0) :
    ∃ (g : TorsionAngle → ℝ) (M : ℝ), 0≤M ∧
      (∀ ζ, ‖g ζ‖≤M ∧ -((Fintype.card ι : ℝ)⁻¹)≤g ζ) ∧
      g torsionAngleOne = -((Fintype.card ι : ℝ)⁻¹) ∧
      ∀ ζ, (∑ i,g (torsionAnglePow ζ (w i))) =
        (((R.map (algebraMap ℤ ℂ)).rootMultiplicity ζ.val : ℕ) : ℝ) -
          (if ζ.val=1 then 1 else 0) := by
  classical
  let f := algebraMap ℤ ℂ
  have hnz (z : ℂ) (hz : ‖z‖<1) : H z≠0 := (hH z hz).2.1
  obtain ⟨r,K,L,_,hr1,hK,hL,hb⟩ :=
    reduced_quotient_log_envelope w hw A U R H hU0 hR0 hnz
      (fun z hz => (hH z hz).2.2.1) (fun z hz => (hH z hz).2.2.2)
  have he := (tendsto_order.1 radialParameter_tendsto_one).1 r hr1
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.1 he
  let T := max T₀ 1
  have hT : 1≤T := le_max_right _ _
  let M := K+L+L*Real.log 2
  have hM : 0≤M := by
    have H2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  let a (ζ : TorsionAngle) := clampedAngularLog H ζ.val T
  have hab (ζ : TorsionAngle) (x : ℝ) : ‖a ζ x‖≤M :=
    clampedAngularLog_bound H (torsionAngle_norm ζ) r K L T hT
      (fun y hy => (hT₀ y ((le_max_left _ _).trans hy)).le) hK hL hb x
  have hac (ζ : TorsionAngle) : Continuous (a ζ) :=
    clampedAngularLog_continuous H (torsionAngle_norm ζ) (zero_lt_one.trans_le hT)
      (fun z hz => ⟨(hH z hz).1,hnz z hz⟩)
  have hR : R.map f ≠ 0 := by
    intro he
    have H0 := congrArg (fun P : ℂ[X] => P.coeff 0) he
    rw [Polynomial.coeff_map,hR0,map_one,Polynomial.coeff_zero] at H0
    exact one_ne_zero H0
  have hEq (ζ : TorsionAngle) :=
    angular_sum_slope w hw H (R.map f) hR hnz (fun z hz => by
      rw [eval_map]; exact (hH z hz).2.2.2) T M hT hM (torsionAngle_norm ζ)
      (fun i x => hab (torsionAnglePow ζ (w i)) x)
  let d : ℝ := Fintype.card ι
  have hd : 0<d := by
    change (0:ℝ) < (Fintype.card ι : ℕ)
    exact_mod_cast (Fintype.card_pos (α:=ι))
  obtain ⟨hlo,ha⟩ := angular_log_lower_and_anchor A H (U.map f) T d hT hd hnz
    (fun z hz => by rw [eval_map]; exact hUt z hz)
    (fun z hz => by rw [eval_map]; exact (hH z hz).2.2.1)
    (fun s hs hs1 => zero_lt_one.trans_le (radialIndicator_one_le A hA hs hs1))
    (positive_radial_log_slope w hw A hA N C hc hcount)
  obtain ⟨g,hg,hge,hga⟩ := exists_radial_mean_profile a hac M hM hab
    (fun i => Real.log (w i : ℝ)) (fun ζ i => torsionAnglePow ζ (w i))
    (fun ζ => ((R.map f).rootMultiplicity ζ.val:ℝ)-(if ζ.val=1 then 1 else 0))
    hEq (fun _ => -d⁻¹) (fun ζ => hlo ζ.val (torsionAngle_norm ζ) (torsionAngle_not_nontorsion ζ))
    torsionAngleOne (-d⁻¹) ha
  exact ⟨g,M,hM,hg,hga,hge⟩

#print axioms exists_normalized_angular_profile
end KiwiLean.P3a
