import Mathlib.Tactic
import Mathlib.Basic.Real.Basic

namespace KiwiLean.Wave11F
noncomputable section

def potential (z : ℝ) : ℝ := z^2-4*z
def localD (u d : ℝ) : ℝ := 4*d^2-8*u*d^2-4*u^2*d^4

theorem potential_difference {z d : ℝ} (hz : z≠0) :
    potential z-potential (z-2*d^2/z)=localD (1/z) d := by
  unfold potential localD
  field_simp
  ring

theorem reciprocal_gap {z p C : ℝ} (hz : 0<z) (hp : z≤p) (hC : p-z≤C/z) :
    0≤1/z-1/p ∧ 1/z-1/p≤C*(1/z)^3 := by
  have Hp : 0<p := hz.trans_le hp
  have HC : 0≤C := by
    have H := (le_div_iff₀ hz).mp hC
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) hz.le]
  constructor
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le hz hp)
  · calc
      _ = (p-z)/(z*p) := by field_simp
      _ ≤ (C/z)/(z*p) := div_le_div_of_nonneg_right hC (by positivity)
      _ ≤ (C/z)/(z*z) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hp hz.le)
      _ = _ := by field_simp

theorem pivot_approx {u invP invQ a b c : ℝ}
    (hu : 0≤u) (hu' : u≤1) (ha : 1≤a) (ha2 : a≤2) (hae : a-1≤4*u)
    (hb : b=1+a^2*invQ) (hb1 : 1≤b) (hbe : b-1≤4*u)
    (hc : c=1+b^2*invP)
    (hP : 0≤u-invP) (hP' : u-invP≤8*u^3)
    (hQ : 0≤u-invQ) (hQ' : u-invQ≤16*u^3) :
    |c-(1+u+2*u^2)|≤300*u^3 := by
  have hU₀ : u^3≤u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sq_nonneg u)]
  have hA₁ : 0≤a^2-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0≤a+1)]
  have hA₂ : a^2-1≤12*u := by
    nlinarith [mul_le_mul_of_nonneg_left (show a+1≤3 by linarith) (sub_nonneg.mpr ha)]
  have hU : 0 ≤ invQ := by
    by_cases h : 0 ≤ invQ
    · exact h
    · have hp : a^2>0 := by positivity
      have hh := mul_neg_of_pos_of_neg hp (lt_of_not_ge h)
      linarith
  have HB : b-1-u=(a^2-1)*invQ-(u-invQ) := by rw [hb]; ring
  have HB_lo : -(16*u^2)≤b-1-u := by
    rw [HB]
    linarith [mul_nonneg hA₁ hU]
  have HB_hi : b-1-u≤12*u^2 := by
    rw [HB]
    have H := mul_le_mul hA₂ (show invQ≤u by linarith) hU (by positivity : 0≤12*u)
    nlinarith
  have Hsq : 0≤(b-1)^2 ∧ (b-1)^2≤16*u^2 := by
    have HA : 0≤4*u-(b-1) := by linarith
    have HB : 0≤4*u+(b-1) := by linarith
    exact ⟨sq_nonneg _,by nlinarith [mul_nonneg HA HB]⟩
  have B_lo : -(32*u^2)≤b^2-(1+2*u) := by nlinarith [Hsq.1]
  have B_hi : b^2-(1+2*u)≤40*u^2 := by nlinarith [Hsq.2]
  have hB₂ := show 0≤b^2 by positivity
  have hB3 : b^2≤25 := by
    have H : b≤5 := by linarith
    nlinarith [mul_nonneg (show 0≤5-b by linarith) (show 0≤5+b by linarith)]
  have E : c-(1+u+2*u^2)=(b^2-(1+2*u))*u-b^2*(u-invP) := by rw [hc]; ring
  -- In the application b ≤ 2; here the weaker b ≤ 5 still gives a uniform cubic bound.
  have HC₁ := mul_le_mul_of_nonneg_right B_lo hu
  have HC₂ := mul_le_mul_of_nonneg_right B_hi hu
  have HC₃ := mul_le_mul hB3 hP' hP (by norm_num : (0:ℝ)≤25)
  have hcM := mul_nonneg hB₂ hP
  rw [E,abs_le]
  constructor <;> nlinarith

theorem local_cancellation {u d : ℝ} (hu : 0≤u) (hur : u≤1/4)
    (hd : 1≤d) (hd' : d≤2) (hE : |d-(1+u+2*u^2)|≤300*u^3) :
    |localD u d-4|≤100000*u^3 := by
  let c := 1+u+2*u^2
  have hu₁ : u≤1 := by linarith
  have hu₂ : u^2≤u := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu₁)]
  have hc0 : 0≤c := by dsimp [c]; positivity
  have hc2 : c≤2 := by dsimp [c]; nlinarith
  have HE : localD u d-localD u c=(d-c)*(d+c)*(4-8*u-4*u^2*(d^2+c^2)) := by
    unfold localD
    ring
  have HS : |d+c|≤4 := by rw [abs_of_nonneg (by linarith)]; linarith
  have HSq : d^2+c^2≤8 := by
    nlinarith [mul_nonneg (show 0≤2-d by linarith) (show 0≤2+d by linarith),
      mul_nonneg (show 0≤2-c by linarith) (show 0≤2+c by linarith)]
  have hUSq : u^2≤1 := hu₂.trans hu₁
  have HF : |4-8*u-4*u^2*(d^2+c^2)|≤44 := by
    rw [abs_le]
    have H := mul_le_mul hUSq HSq (by positivity : 0≤d^2+c^2) (by norm_num : (0:ℝ)≤1)
    have H₀ : 0≤u^2*(d^2+c^2) := by positivity
    constructor <;> nlinarith
  have H₁ : |localD u d-localD u c|≤52800*u^3 := by
    rw [HE,abs_mul,abs_mul]
    change |d-c|≤300*u^3 at hE
    have H := mul_le_mul (mul_le_mul hE HS (abs_nonneg _) (by positivity)) HF (abs_nonneg _) (by positivity : 0≤300*u^3*4)
    nlinarith
  let P := 64*u^7+128*u^6+224*u^5+224*u^4+196*u^3+144*u^2+72*u+40
  have HP : localD u c-4=-(u^3*P) := by
    unfold localD
    dsimp [c,P]
    ring
  have Hpow (j : ℕ) : u^j≤1 := pow_le_one₀ hu hu₁
  have HPN : 0≤P := by dsimp [P]; positivity
  have HPL : P≤1092 := by dsimp [P]; linarith [Hpow 7,Hpow 6,Hpow 5,Hpow 4,Hpow 3,Hpow 2]
  have H₂ : |localD u c-4|≤1092*u^3 := by
    rw [HP,abs_neg,abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left HPL (show 0≤u^3 by positivity)]
  have He : localD u d-4=(localD u d-localD u c)+(localD u c-4) := by ring
  rw [He]
  exact (abs_add_le ..).trans (by linarith [show 0≤u^3 by positivity])

#print axioms potential_difference
#print axioms local_cancellation
end
end KiwiLean.Wave11F
