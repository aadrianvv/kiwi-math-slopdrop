import Mathlib

/-! A concrete choice of polynomial losses. All the error terms in
the probability comparison are handled separately. -/
namespace KiwiLean.P5d.Gain
open Filter Real
open scoped NNReal
noncomputable section

def noise (N k : ℝ) := 12*k/√N
def threshold (k : ℝ) := 12*k
def shift (k : ℝ) := 1/k^4
def radiusConst (d : ℕ) := 312+144*((d:ℝ)+1)
def radius (d : ℕ) (N k : ℝ) := radiusConst d * k^5 / √N

def keep (k : ℕ) : ℝ≥0 := (1-1/(2*((k:ℝ)+1))).toNNReal

theorem keep_eq (k : ℕ) : (keep k : ℝ) = 1-1/(2*((k:ℝ)+1)) := by
  refine Real.coe_toNNReal _ (sub_nonneg.mpr ?_)
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

structure Ready (d : ℕ) (V v C : ℝ) (N k : ℕ) : Prop where
  pos : 0 < k
  small : shift k ≤ 1
  product : shift k * d ≤ 1
  reject : keep k < 1
  cost : ((k:ℝ)+1)*(1-(keep k:ℝ)) ≤ 1/2
  density : shift k * (threshold k)^2 ≤ v*(1-(keep k:ℝ))
  variance : 2*V ≤ N*(noise N k)^2
  gap : 14*(noise N k) ≤ shift k*(radius d N k-2*(6*noise N k)*((d:ℝ)+1))-2*(6*noise N k)
  mass : 2*(1+k*(C*N*(2*radius d N k)^2)) ≤ (k:ℝ)^13

private theorem density {k : ℕ} (hk : (1:ℝ) ≤ k) {v : ℝ} (hv : 576 ≤ v*k) :
    shift k * (threshold k)^2 ≤ v*(1-(keep k:ℝ)) := by
  have hp := zero_lt_one.trans_le hk
  rw [keep_eq,sub_sub_cancel,shift,threshold]
  field_simp
  nlinarith only [hk,mul_le_mul_of_nonneg_right hv hp.le]

private theorem gap (d : ℕ) {N k : ℝ} (hN : 0 < N) (hk : 0 < k) (hs : shift k ≤ 1) :
    14*(noise N k) ≤ shift k*(radius d N k-2*(6*noise N k)*((d:ℝ)+1))-2*(6*noise N k) := by
  have he : shift k * radius d N k = (26 + 12*((d:ℝ)+1)) * noise N k := by
    unfold shift radius radiusConst noise
    field_simp
    ring
  have hh := mul_le_mul_of_nonneg_right hs
    (by unfold noise; positivity : 0 ≤ 2*(6*noise N k)*((d:ℝ)+1))
  rw [mul_sub,he]
  linarith only [hh]

private theorem mass (d : ℕ) {N k C : ℝ} (hN : 0 < N) (hk : 1 ≤ k)
    (hc : 2 + 8*C*(radiusConst d)^2 ≤ k) :
    2*(1+k*(C*N*(2*radius d N k)^2)) ≤ k^13 := by
  have he : C*N*(2*radius d N k)^2 = 4*C*(radiusConst d)^2 * k^10 := by
    rw [radius,mul_pow,div_pow,sq_sqrt hN.le]
    field_simp
    ring
  have hp : 1 ≤ k^11 := one_le_pow₀ hk
  have hh := mul_le_mul_of_nonneg_right hc (zero_le_one.trans hp)
  rw [he]
  refine le_trans (b := k^12) ?_ (pow_le_pow_right₀ hk (by decide))
  linarith only [hh,hp]

theorem ready (d : ℕ) (V v C : ℝ) (hv : 0 < v) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 0 < N → Ready d V v C N k := by
  have ht : Tendsto (fun k : ℕ ↦ (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (d:ℝ)),ht.eventually (eventually_ge_atTop (576/v)),
    ht.eventually (eventually_ge_atTop (2*V)),
    ht.eventually (eventually_ge_atTop (2 + 8*C*(radiusConst d)^2))] with k hk hd h₁ h₂ h₃
  intro N hN
  have hp := zero_lt_one.trans_le hk
  have hs : shift k ≤ 1 := (div_le_one (by positivity : 0 < (k:ℝ)^4)).mpr (one_le_pow₀ hk)
  refine ⟨Nat.cast_pos.mp hp,hs,?_,?_,?_,?_,?_,gap d (by positivity) hp hs,
    mass d (by positivity) hk h₃⟩
  · rw [shift,div_mul_eq_mul_div,one_mul]
    exact (div_le_one (by positivity)).mpr
      (hd.trans (le_self_pow₀ hk (by decide : (4:ℕ) ≠ 0)))
  · have hh : (keep k:ℝ) < 1 := by rw [keep_eq]; exact sub_lt_self _ (by positivity)
    exact_mod_cast hh
  · rw [keep_eq,sub_sub_cancel]
    exact le_of_eq (by field_simp)
  · exact density hk (by rw [mul_comm]; exact (div_le_iff₀ hv).mp h₁)
  · rw [noise,div_pow,sq_sqrt (Nat.cast_nonneg _),mul_div_cancel₀ _ (by positivity)]
    exact h₂.trans (by nlinarith)

#print axioms ready
end
end KiwiLean.P5d.Gain
