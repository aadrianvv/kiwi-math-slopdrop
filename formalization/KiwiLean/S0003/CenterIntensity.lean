import KiwiLean.S0003.CenterExpansion

/-! Exact cancellation of the mesh factor and the vacancy probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology

lemma center_exponential {d : ℕ} (hd : 0 < d) {A r : ℝ} (ha : 0 < A) (hr : 0 < r)
    (b : (d:ℝ) ≤ center d A r)
    (e : balance d (center d A r) = d * log (1/r) + log A) :
    exp (center d A r) = (center d A r)^d * (1/r)^d * A := by
  have hp : 0 < center d A r := (by positivity : 0 < (d:ℝ)).trans_le b
  unfold balance at e
  have q : center d A r = (d:ℝ) * log (center d A r) + d * log (1/r) + log A := by
    linarith
  calc
    exp (center d A r) = exp ((d:ℝ) * log (center d A r) + d * log (1/r) + log A) :=
      congrArg exp q
    _ = _ := by
      rw [exp_add, exp_add, Real.exp_nat_mul, Real.exp_nat_mul, exp_log hp, exp_log
        (by positivity), exp_log ha]

theorem center_intensity {d : ℕ} (hd : 0 < d) {A : ℝ} (ha : 0 < A)
    {ι : Type*} {l : Filter ι} {r x : ι → ℝ} {a : ℝ}
    (hr : Tendsto r l (𝓝[>] 0)) (hx : Tendsto x l (𝓝 a)) :
    Tendsto (fun i => (1 / r i)^d * (center d A (r i) + x i)^d *
      exp (-(center d A (r i) + x i))) l (𝓝 (exp (-a) / A)) := by
  have t := (tendsto_const_nhds (x := (1:ℝ))).add (hx.div_atTop (center_large hd hr A))
  have te : Tendsto (fun i => exp (-x i)) l (𝓝 (exp (-a))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hx.neg
  have g := ((t.pow d).mul te).div_const A
  rw [add_zero,one_pow,one_mul] at g
  refine g.congr' ?_
  filter_upwards [center_eventually hd hr A, hr.eventually self_mem_nhdsWithin] with i hi hp
  have rp : 0 < r i := hp
  have bp : 0 < center d A (r i) := (by positivity : 0 < (d:ℝ)).trans_le hi.1
  rw [neg_add, exp_add, exp_neg (center d A (r i)), center_exponential hd ha rp hi.1 hi.2]
  have k : 1 + x i / center d A (r i) = (center d A (r i) + x i) / center d A (r i) := by
    rw [add_div, div_self bp.ne']
  rw [k, div_pow]
  field_simp

#print axioms center_intensity

end KiwiLean.S0003
