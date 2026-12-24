import KiwiLean.R404.Dec23GPSQuadRusso
import KiwiLean.R404.Dec23GPSActivatedClocks

/-! Continuity at zero of the near-critical finite physical observables.
A uniform bound on the actual rate-normalized expected pivotal count in
a unit microscopic critical window suffices. No assumed convergence of
perturbed probabilities or of any continuum path is used. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSMarks
variable {d : Set (GPSQuad.Quad Plane)}

theorem displacement_bound {r : ℝ} (hr : 0≤r) (t : ℝ) :
    |rawBias r t-1/2| ≤ r*|t|/2 := by
  by_cases ht : t<0
  · have H := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr ht.le)
    have E := Real.add_one_le_exp (r*t)
    rw [rawBias,ite_eq_left ht,abs_of_nonpos (by linarith only [H]),abs_of_neg ht]
    linarith
  · have H := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr (not_lt.mp ht)))
    have E := Real.add_one_le_exp (-(r*t))
    rw [rawBias,ite_eq_right ht,abs_of_nonneg (by linarith only [H]),abs_of_nonneg (not_lt.mp ht)]
    linarith

def pivotalSum {R : ℝ} (rp : 0<R) (S : Finset d) (p : Bias) : ℝ :=
  ∑ i : aroundAll rp S, (siteLaw p).real (siteFlip (qEvent rp S) i.val)
def probOn {R : ℝ} (rp : 0<R) (S : Finset d) (p : Bias) : ℝ := (siteLaw p).real (qEvent rp S)

theorem pivotalSum_nonneg {R : ℝ} (rp : 0<R) (S : Finset d) (p : Bias) :
    0≤pivotalSum rp S p := Finset.sum_nonneg (fun _ _ => measureReal_nonneg)

theorem physical_bias_bound {R r C : ℝ} (rp : 0<R) (hr : 0<r) (S : Finset d) (p : Bias)
    (bound : ∀ b : Bias, |b.val-1/2| ≤ |p.val-1/2| → r*pivotalSum rp S b ≤ C) :
    |probOn rp S p - probOn rp S half| ≤ |p.val-1/2| *(C/r) := by
  have P {a b : Bias} (ab : a.val<b.val) := physical_joint_russo rp S a b ab
  rcases lt_trichotomy p.val (1/2:ℝ) with h|h|h
  · have h' : p.val < half.val := h
    obtain ⟨b,hb,eq⟩ := P h'
    change b.val∈Ioo p.val (1/2:ℝ) at hb
    change probOn rp S half - probOn rp S p = (1/2-p.val)*pivotalSum rp S b at eq
    have B : |b.val-1/2|≤|p.val-1/2| := by
      rw [abs_of_neg (sub_neg.mpr hb.2),abs_of_neg (sub_neg.mpr h)]
      linarith [hb.1]
    have N := mul_nonneg (sub_nonneg.mpr h.le) (pivotalSum_nonneg rp S b)
    rw [abs_of_nonpos (by linarith only [eq,N]),abs_of_neg (sub_neg.mpr h)]
    have bc : pivotalSum rp S b≤C/r := (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using bound b B)
    nlinarith only [eq,mul_le_mul_of_nonneg_left bc (sub_nonneg.mpr h.le)]
  · have e : p=half := Subtype.ext h
    simp [e,half]
  · have h' : half.val < p.val := h
    obtain ⟨b,hb,eq⟩ := P h'
    change b.val∈Ioo (1/2:ℝ) p.val at hb
    change probOn rp S p - probOn rp S half = (p.val-1/2)*pivotalSum rp S b at eq
    have B : |b.val-1/2|≤|p.val-1/2| := by
      rw [abs_of_pos (sub_pos.mpr hb.1),abs_of_pos (sub_pos.mpr h)];linarith [hb.2]
    have N := mul_nonneg (sub_nonneg.mpr h.le) (pivotalSum_nonneg rp S b)
    rw [abs_of_nonneg (eq.symm ▸ N),abs_of_pos (sub_pos.mpr h),eq]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mpr (by simpa only [mul_comm] using bound b B))
      (sub_nonneg.mpr h.le)

theorem physical_critical_stability {R r C : ℝ} (rp : 0<R) (hr : 0<r) (hC : 0≤C)
    (S : Finset d) {t : ℝ} (ht : |t|≤2)
    (piv : ∀ p : Bias, |p.val-1/2| ≤ r → r*pivotalSum rp S p≤C) :
    |probOn rp S (biasAt r hr.le t) - probOn rp S half| ≤ C*|t|/2 := by
  let p := biasAt r hr.le t
  have H := displacement_bound hr.le t
  have D : |p.val-1/2| ≤ r := H.trans (by nlinarith only [mul_le_mul_of_nonneg_left ht hr.le])
  refine (physical_bias_bound rp hr S p (fun b h => piv b (h.trans D))).trans ?_
  calc
    _ ≤ r*|t|/2*(C/r) := mul_le_mul_of_nonneg_right H (div_nonneg hC hr.le)
    _ = _ := by field_simp

theorem moving_zero_joint {Rs rs ts : ℕ → ℝ} (rp : ∀ n, 0<Rs n) (hr : ∀ n, 0<rs n)
    (S : Finset d) {C L : ℝ} (hC : 0≤C) (time : Tendsto ts atTop (𝓝 0))
    (piv : ∀ᶠ n in atTop, ∀ p : Bias, |p.val-1/2|≤rs n → rs n*pivotalSum (rp n) S p≤C)
    (critical : Tendsto (fun n => probOn (rp n) S half) atTop (𝓝 L)) :
    Tendsto (fun n => probOn (rp n) S (biasAt (rs n) (hr n).le (ts n))) atTop (𝓝 L) := by
  have t0 : Tendsto (fun n => |ts n|) atTop (𝓝 0) := by simpa using time.abs
  have small := t0.eventually (eventually_lt_nhds (show (0:ℝ)<2 by norm_num))
  have vanish : Tendsto (fun n => probOn (rp n) S (biasAt (rs n) (hr n).le (ts n)) - probOn (rp n) S half) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) _
      (show Tendsto (fun n => C*|ts n|/2) atTop (𝓝 0) by simpa using (t0.const_mul C).div_const 2)
    filter_upwards [small,piv] with n hn H
    exact physical_critical_stability (rp n) (hr n) hC S hn.le H
  simpa only [sub_add_cancel,zero_add] using vanish.add critical

#print axioms physical_critical_stability
#print axioms moving_zero_joint
end KiwiLean.R404.Triangular.GPSPlane
