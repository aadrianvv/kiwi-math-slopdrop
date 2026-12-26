import KiwiLean.S0003.WeightedRates

/-! Uniform time decay down to level one. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Rayleigh
open Filter Real
open scoped Topology

variable {ι : Type*} {l : Filter ι} {w m : ι → ℝ} {a b : ℝ}

lemma weighted_decay (ap : 0 < a) (nn : ∀ᶠ i in l, 0 ≤ w i)
    (mp : ∀ᶠ i in l, 0 < m i) (rate : Tendsto (fun i => w i * m i) l (𝓝 0)) :
    Tendsto (fun i => w i * exp (b - a/m i)) l (𝓝 0) := by
  have B := rate.mul_const (exp b / a)
  rw [zero_mul] at B
  apply squeeze_zero' _ _ B
  · filter_upwards [nn] with i hi
    exact mul_nonneg hi (exp_pos _).le
  filter_upwards [nn,mp] with i hi hp
  have H := add_one_le_exp (a/m i)
  have J : exp (-(a/m i)) ≤ m i / a := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),mul_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show a/m i ≤ exp (a/m i) by linarith) (by positivity : 0 ≤ m i / a))
    exact le_of_eq (by field_simp)
  rw [sub_eq_add_neg,exp_add]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left J (exp_pos b).le)
    hi).trans (le_of_eq (by ring))

theorem weighted_budget {x p t δ : ι → ℝ} {V g C : ℝ} (nn : ∀ᶠ i in l, 0 ≤ w i)
    (hx : Tendsto x l (𝓝 0)) (hd : Tendsto δ l (𝓝 0))
    (decay : Tendsto (fun i => w i * exp (g - (g/2)*t i)) l (𝓝 0))
    (rx : Tendsto (fun i => w i * x i) l (𝓝 0))
    (rs : Tendsto (fun i => w i^2 * x i) l (𝓝 0))
    (rp : Tendsto (fun i => w i * p i) l (𝓝 0))
    (rd : Tendsto (fun i => w i * δ i) l (𝓝 0)) :
    Tendsto (fun i => w i * relativeBudget V g C (x i) (t i) (p i) (δ i)) l (𝓝 0) := by
  have B : Tendsto (fun i => w i ^ 2 * (V*x i/g)) l (𝓝 0) := by
    have H := (rs.const_mul V).div_const g
    rw [mul_zero,zero_div] at H
    exact H.congr fun i => by ring
  have E := ((decay.const_mul (C*√V)).add
    ((((weighted_exp hx rx).mul_const (C*√V)).add ((weighted_sqrt nn B).const_mul C)).add rp))
  have L := (E.mul hd.rexp).add (weighted_exp hd rd)
  simp only [mul_zero,zero_mul,zero_add] at L
  refine L.congr fun i => ?_
  unfold relativeBudget budget
  ring

end KiwiLean.S0003.Rayleigh
