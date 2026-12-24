import KiwiLean.R007.MiddleMean

/-! # Opposite exponential tilts create first-order margins with second-order net charge -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Middle
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

def target (x r : ℝ) := x * exp (-(r*x)) / (1 - exp (-(r*x)))

private theorem small_exp {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    x/2 ≤ 1-exp (-x) ∧ 1-exp (-x) ≤ x := by
  have he : exp (-x)*exp x = 1 := by rw [←exp_add]; simp
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp x) (exp_pos (-x)).le
  constructor
  · nlinarith [mul_nonneg hx (sub_nonneg.mpr h1)]
  linarith [add_one_le_exp (-x)]

private theorem quarter {x : ℝ} (h1 : x ≤ 1) : 1/4 ≤ exp (-x) := by
  have h : 1/2 ≤ exp (-x/2) := by linarith [add_one_le_exp (-x/2)]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h 2
  rw [←exp_nat_mul,show (↑(2:ℕ):ℝ)*(-x/2) = -x by push_cast; ring] at he
  linarith

private theorem shifts {v y x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (hv : 1/4 ≤ v) (hv' : v ≤ 1) (ha : x/2 ≤ 1-v) (ha' : 1-v ≤ x)
    (hb : x/8 ≤ y-v) (hd : 1-v*y ≤ 2*x) (_he : 0 ≤ y) (hy : y ≤ 1)
    (hf : t*x/2 ≤ 1-y) (hf' : 1-y ≤ t*x) :
    let a := x*v/(y-v)-x*v/(1-v)
    let b := x*v/(1-v)-x*(v*y)/(1-v*y)
    t/16 ≤ b ∧ b ≤ a ∧ a ≤ 16*t ∧ a-b ≤ 64*t^2 := by
  intro a b
  have hp : 0 < 1-v := by linarith
  have hq : 0 < y-v := by linarith
  have hr : 1-v ≤ 1-v*y := by nlinarith
  have hr' := hp.trans_le hr
  let z := x*v*(1-y)
  have hz : t*x^2/8 ≤ z := by
    unfold z
    apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left hv hx.le) hf
      (by positivity) (mul_nonneg hx.le (by linarith : 0 ≤ v)))
    exact le_of_eq (by ring)
  have hz' : z ≤ x^2*t := by
    unfold z
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hv' hx.le) hf'
      (sub_nonneg.mpr hy) (by positivity))
    exact le_of_eq (by ring)
  have hz0 : 0 ≤ z := (by positivity : 0 ≤ t*x^2/8).trans hz
  have ea : a = z/((y-v)*(1-v)) := by unfold a z; field_simp; ring
  have eb : b = z/((1-v*y)*(1-v)) := by unfold b z; field_simp; ring
  have hupper : a ≤ 16*t := by
    rw [ea,div_le_iff₀ (by positivity)]
    apply hz'.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul hb ha (by positivity) hq.le)
      (by positivity : 0 ≤ 16*t))
    exact le_of_eq (by ring)
  refine ⟨?_,?_,hupper,?_⟩
  · rw [eb,le_div_iff₀ (by positivity)]
    apply le_trans _ hz
    apply (mul_le_mul_of_nonneg_left (mul_le_mul hd ha' hp.le (by positivity))
      (by positivity : 0 ≤ t/16)).trans_eq
    ring
  · rw [eb,ea]
    exact div_le_div_of_nonneg_left hz0 (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith : y-v ≤ 1-v*y) hp.le)
  have he' : (a-b)*(1-v*y) = a*((1-y)*(1+v)) := by
    rw [sub_mul,eb,show (1-v*y)*(1-v) = (1-v)*(1-v*y) by ring,←div_div,
      div_mul_cancel₀ _ hr'.ne',ea,show (y-v)*(1-v) = (1-v)*(y-v) by ring,←div_div]
    field_simp
    ring
  apply le_of_mul_le_mul_right _ hr'
  rw [he']
  apply (mul_le_mul hupper (mul_le_mul hf' (by linarith : 1+v ≤ 2) (by linarith)
    (by positivity)) (mul_nonneg (sub_nonneg.mpr hy) (by linarith : 0 ≤ 1+v))
    (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (ha.trans hr) (by positivity : 0 ≤ 64*t^2))
  exact le_of_eq (by ring)

theorem drifts {x t : ℝ} (hx : 0 < x) (h1 : x ≤ 1) (ht : 0 ≤ t) (h2 : t ≤ 1/2) :
    let a := target x (1-t) - target x 1
    let b := target x 1 - target x (1+t)
    t/16 ≤ b ∧ b ≤ a ∧ a ≤ 16*t ∧ a-b ≤ 64*t^2 := by
  let v := exp (-x)
  let y := exp (-(t*x))
  have hv : 1/4 ≤ v := quarter h1
  have hv' : v ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hy : y ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hy' : 0 < y := exp_pos _
  have hb : x/8 ≤ y-v := by
    have hh : v*exp ((1-t)*x) = y := by unfold v y; rw [←exp_add]; ring_nf
    have hu := mul_le_mul_of_nonneg_left (add_one_le_exp ((1-t)*x)) (exp_pos (-x)).le
    rw [←hh]
    change v*_ ≤ v*_ at hu
    nlinarith only [hu,mul_le_mul hv (show x/2 ≤ (1-t)*x by nlinarith)
      (by positivity) (by linarith : 0 ≤ v)]
  have hd : 1-v*y ≤ 2*x := by
    unfold v y
    rw [←exp_add]
    nlinarith [add_one_le_exp (-x + -(t*x))]
  have hf := small_exp (mul_nonneg ht hx.le) (by nlinarith : t*x ≤ 1)
  have hh := shifts hx ht hv hv' (small_exp hx.le h1).1 (small_exp hx.le h1).2 hb hd
    hy'.le hy hf.1 hf.2
  have ha : target x (1-t) = x*v/(y-v) := by
    rw [target,show exp (-((1-t)*x)) = v/y by unfold v y; rw [←exp_sub]; ring_nf]
    rw [show 1-v/y = (y-v)/y by field_simp,←mul_div_assoc,div_div_div_cancel_right₀ hy'.ne']
  have hc : target x (1+t) = x*(v*y)/(1-v*y) := by
    rw [target,show exp (-((1+t)*x)) = v*y by unfold v y; rw [←exp_add]; ring_nf]
  rw [ha,hc,show target x 1 = x*v/(1-v) by simp [target,v]]
  exact hh

#print axioms drifts
end KiwiLean.R007.Switch.Low.Middle
