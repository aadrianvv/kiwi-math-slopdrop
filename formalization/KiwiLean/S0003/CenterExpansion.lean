import KiwiLean.S0003.Centering

/-! Asymptotic expansion of the large centering root as the radius goes to zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology

variable {d : ℕ} (hd : 0 < d) {ι : Type*} {l : Filter ι} {r : ι → ℝ}
  (hr : Tendsto r l (𝓝[>] 0))

include hr in
lemma radius_log : Tendsto (fun i => log (1 / r i)) l atTop := by
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hr)

include hd hr

lemma center_rhs (A : ℝ) :
    Tendsto (fun i => d * log (1 / r i) + log A) l atTop :=
  tendsto_atTop_add_const_right l _ ((radius_log hr).const_mul_atTop (by positivity))

lemma center_eventually (A : ℝ) :
    ∀ᶠ i in l, (d:ℝ) ≤ center d A (r i) ∧
      balance d (center d A (r i)) = d * log (1/r i) + log A := by
  filter_upwards [(center_rhs hd hr A).eventually (eventually_ge_atTop (balance d d))]
    with i hi using center_spec hd A _ hi

lemma center_large (A : ℝ) : Tendsto (fun i => center d A (r i)) l atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [center_eventually hd hr A,
    (center_rhs hd hr A).eventually (eventually_ge_atTop (balance d (max b d)))]
    with i hi h
  by_contra! e
  have f := balance_strict hd (mem_Ici.mpr hi.1) (mem_Ici.mpr (le_max_right b (d:ℝ)))
    (e.trans_le (le_max_left _ _))
  rw [hi.2] at f
  exact f.not_ge h

lemma center_ratio (A : ℝ) :
    Tendsto (fun i => center d A (r i) / log (1/r i)) l (𝓝 (d:ℝ)) := by
  have num : Tendsto (fun i => (d:ℝ) + log A / log (1/r i)) l (𝓝 (d:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (d:ℝ))).add
      ((radius_log hr).const_div_atTop (log A))
  have den := (balance_ratio d).comp (center_large hd hr A)
  have f := num.div den one_ne_zero
  rw [div_one] at f
  refine f.congr' ?_
  filter_upwards [center_eventually hd hr A, (center_large hd hr A).eventually
    (eventually_gt_atTop 0), (radius_log hr).eventually (eventually_gt_atTop 0),
    (center_rhs hd hr A).eventually (eventually_gt_atTop 0)] with i hi hb ht hq
  change ((d:ℝ) + log A / log (1/r i)) / (balance d (center d A (r i)) / center d A (r i)) = _
  rw [hi.2]
  field_simp

theorem center_expansion {A : ℝ} (ha : 0 < A) :
    Tendsto (fun i => center d A (r i) -
      (d * log (1/r i) + d * log (log (1/r i)) + log (A * (d:ℝ)^d))) l (𝓝 0) := by
  have dp : 0 < (d:ℝ) := by positivity
  have t := ((center_ratio hd hr A).log dp.ne').sub (tendsto_const_nhds (x := log d))
  have g := t.const_mul (d:ℝ)
  rw [sub_self, mul_zero] at g
  refine g.congr' ?_
  filter_upwards [center_eventually hd hr A, (radius_log hr).eventually (eventually_gt_atTop 0)]
    with i hi h
  have b := dp.trans_le hi.1
  have e := hi.2
  unfold balance at e
  rw [Real.log_div b.ne' h.ne', Real.log_mul ha.ne' (by positivity), Real.log_pow]
  linarith

#print axioms center_expansion

end KiwiLean.S0003
