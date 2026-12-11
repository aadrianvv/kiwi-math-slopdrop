import Mathlib.Tactic
import Mathlib.Basic.Real.Basic

/-! Exact scalar inequalities driving the connected-palette lower bound.
The subsequent packing argument must establish the incidence and charging
hypotheses; this module does not assume or prove any geometric assertions. -/
namespace KiwiLean.AuditA4
noncomputable section

def oddRate (s : ℝ) : ℝ := s/2+1-1/(2*s)
def evenRate (k : ℝ) : ℝ := k/2+1-1/k
def forestRate (s m : ℝ) : ℝ := s/2+1-(1+m^2)/(2*s)

theorem oddRate_mono {s k : ℝ} (hs : 0<s) (hsk : s≤k) :
    oddRate s≤oddRate k := by
  have hk : 0<k := hs.trans_le hsk
  have H := one_div_le_one_div_of_le (show 0<2*s by positivity) (show 2*s≤2*k by linarith)
  unfold oddRate
  linarith

theorem forestRate_le_odd {s m : ℝ} (hs : 0<s) :
    forestRate s m≤oddRate s := by
  unfold forestRate oddRate
  have H := div_le_div_of_nonneg_right (show (1:ℝ)≤1+m^2 by nlinarith [sq_nonneg m])
    (show 0≤2*s by positivity)
  linarith

theorem odd_lower_bound (d : ℝ) {k s m : ℝ} (hd : 0≤d) (hs : 0<s) (hsk : s≤k)
    (hForest : 1≤d * forestRate s m) : 1≤d * oddRate k :=
  hForest.trans (mul_le_mul_of_nonneg_left ((forestRate_le_odd hs).trans (oddRate_mono hs hsk)) hd)

theorem even_forces_large_balanced {k s d m : ℝ}
    (hk : 2≤k) (hs : 0<s) (hsk : s≤k) (hd : 0≤d)
    (hSmall : d * evenRate k < 1) (hForest : 1≤d * forestRate s m) :
    k-1<s ∧ |m|<1 := by
  have H : evenRate k<forestRate s m := by
    by_contra! h
    exact (not_le_of_gt hSmall) (hForest.trans (mul_le_mul_of_nonneg_left h hd))
  have hk0 : 0<k := by linarith
  constructor
  · by_contra! h
    have Hf : forestRate s m≤s/2+1 := by
      unfold forestRate
      have Hn : 0 ≤ (1+m^2)/(2*s) := by positivity
      linarith
    have Hr : 1/k≤1/2 := one_div_le_one_div_of_le (by norm_num) hk
    unfold evenRate at H
    linarith
  · by_contra! h
    have Hm : 1≤m^2 := by
      rw [← sq_abs]
      nlinarith
    have H1 : 1/k ≤ 1/s := one_div_le_one_div_of_le hs hsk
    have H2 : 1/s ≤ (1+m^2)/(2*s) :=
      (le_div_iff₀ (by positivity)).mpr (by
        have hCancel : (1/s)*(2*s)=2 := by field_simp
        rw [hCancel]
        linarith)
    unfold forestRate evenRate at H
    linarith

theorem smaller_test_impossible {k s d b m u : ℝ}
    (hk : 2≤k) (hs : k-1<s) (hd : 0≤d) (hbk : b≤k-1)
    (hm : |m|<1) (hu : |u|≤b-1) (hSmall : d * evenRate k < 1)
    (hTest : 1≤d*(b-((s-1)*(b-1)+m*u)/(2*s))) : False := by
  have hs0 : 0<s := by linarith
  have Hm : -(b-1)≤m*u := by
    have HH : |m*u|≤b-1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hm.le (abs_nonneg _)).trans (by simpa using hu)
    exact (abs_le.mp HH).1
  have Hf : b-((s-1)*(b-1)+m*u)/(2*s)≤ (b+1)/2+(b-1)/s := by
    have H := div_le_div_of_nonneg_right
      (show (s-1)*(b-1)-(b-1)≤(s-1)*(b-1)+m*u by linarith)
      (show 0≤2*s by positivity)
    have E : b-((s-1)*(b-1)-(b-1))/(2*s)=(b+1)/2+(b-1)/s := by field_simp; ring
    linarith
  have Hb : (b-1)/s≤(k-2)/(k-1) := by
    calc
      _ ≤ (k-2)/s := div_le_div_of_nonneg_right (by linarith) hs0.le
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (by linarith) hs.le
  have HE : (k-2)/(k-1)=1-1/(k-1) := by
    calc
      _ = ((k-1)-1)/(k-1) := by ring
      _ = _ := by rw [sub_div,div_self (by linarith : k-1 ≠ 0)]
  have HR : 1/k ≤ 1/(k-1) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have HB : (b+1)/2+(b-1)/s≤evenRate k := by
    unfold evenRate
    linarith
  exact (not_le_of_gt hSmall) (hTest.trans (mul_le_mul_of_nonneg_left (Hf.trans HB) hd))

def evenCapacity (k : ℝ) : ℝ := k^2/2+k-1

theorem even_defect_finish {k P m u e δ : ℝ} (hP : 0≤P) (hmu : 0≤m*u)
    (hCharge : P≤e+δ)
    (hEq : 1+e+δ=P*(k^2-((k-1)^2+m*u)/2)) :
    1≤P*evenCapacity k := by
  unfold evenCapacity
  have H := mul_nonneg hP hmu
  nlinarith

theorem even_run_finish {k P m u e δ : ℝ} (hP : 0≤P) (hm : 0≤m) (hu : 1≤u) (hδ : 0≤δ)
    (hCharge : P*(u-m)/2≤e)
    (hEq : 1+e+δ=P*(k^2-((k-1)^2+m*u)/2)) :
    1≤P*evenCapacity k := by
  have Hmu : 1≤m*u+u-m := by nlinarith [mul_nonneg hm (show 0≤u-1 by linarith)]
  have HP := mul_le_mul_of_nonneg_left Hmu hP
  unfold evenCapacity
  nlinarith

#print axioms even_forces_large_balanced
#print axioms smaller_test_impossible
#print axioms even_defect_finish
#print axioms even_run_finish
end
end KiwiLean.AuditA4
