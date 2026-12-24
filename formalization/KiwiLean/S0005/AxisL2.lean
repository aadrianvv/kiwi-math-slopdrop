import KiwiLean.S0005.AxisDecay

/-! S0005. Bounds on residuals and terminal errors in L² for
the scalar angular observable. -/
noncomputable section
namespace KiwiLean.S0005.Axis
open MeasureTheory Mode Filter Topology
set_option autoImplicit false

namespace Moments
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {o : Data Ω} {d : ℕ} (h : Moments μ o d)

def AM (a i : Mode) : Lp ℂ 2 μ :=
  (Regular.fourth_mul (h.A_mem a) (h.M_mem d i)).toLp _
def AA (a i : Mode) : Lp ℂ 2 μ :=
  (Regular.fourth_mul (h.A_mem a) (h.A_mem i)).toLp _
def R (i j : Mode) : Lp ℂ 2 μ := (h.residual_mem d i j).toLp _
def U2 (a : Mode) : Lp ℂ 2 μ :=
  ((h.occU a).mono_exponent (by norm_num : (2:ENNReal) ≤ 4)).toLp _

omit [IsProbabilityMeasure μ] in
theorem AM_ae (a i : Mode) : ⇑(h.AM a i) =ᵐ[μ] fun ω => o.A a ω * o.M d i ω :=
  MemLp.coeFn_toLp _
omit [IsProbabilityMeasure μ] in
theorem AA_ae (a i : Mode) : ⇑(h.AA a i) =ᵐ[μ] fun ω => o.A a ω * o.A i ω :=
  MemLp.coeFn_toLp _
theorem R_ae (i j : Mode) : ⇑(h.R i j) =ᵐ[μ] o.residual d i j := MemLp.coeFn_toLp _
theorem U2_ae (a : Mode) : ⇑(h.U2 a) =ᵐ[μ] o.U a := MemLp.coeFn_toLp _

omit [IsProbabilityMeasure μ] in
private theorem sq_norm (x : Lp ℂ 2 μ) : ‖x‖^2 = ∫ ω, ‖x ω‖^2 ∂μ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,←integral_complex_ofReal]
  change (RCLike.ofReal ‖x‖ : ℂ)^2 = _
  rw [←inner_self_eq_norm_sq_to_K,L2.inner_def]
  apply integral_congr_ae
  filter_upwards with ω
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl

theorem AM_bound (a i : Mode) : ‖h.AM a i‖^2 ≤ o.diagCost μ d (a.p+a.p) i.p := by
  refine le_trans (le_of_eq ?_) (h.diagonal_le _ i)
  rw [sq_norm,Data.diag]
  apply integral_congr_ae
  filter_upwards [h.AM_ae a i,h.radius] with ω e hr
  rw [e,norm_mul,Data.norm_A _ hr,mul_pow,pow_add,sq]

omit [IsProbabilityMeasure μ] in
theorem AA_bound (a i : Mode) :
    ‖h.AA a i‖^2 = o.moment μ ((a.p+i.p)+(a.p+i.p)) := by
  rw [sq_norm,Data.moment]
  apply integral_congr_ae
  filter_upwards [h.AA_ae a i,h.radius] with ω e hr
  rw [e,norm_mul,Data.norm_A _ hr,Data.norm_A _ hr,pow_add,pow_add,sq]

theorem inner_R (i j k l : Mode) :
    inner ℂ (h.R i j) (h.R k l) = o.pair μ d i.bar j.bar k l := by
  rw [L2.inner_def,Data.pair]
  apply integral_congr_ae
  filter_upwards [h.R_ae i j,h.R_ae k l,h.residual_bar d i j] with ω a b c
  rw [a,b,c,RCLike.inner_apply,Complex.star_def,mul_comm]

theorem R_bound (i j : Mode) :
    ‖h.R i j‖^2 ≤ o.pairCost μ d i.p j.p i.p j.p := by
  have b := h.pair_bound i.bar j.bar i j
  rw [←h.inner_R,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at b
  exact b

theorem R_decay (i j : Mode) {k l : ℕ → Mode} {r s : ℕ}
    (hk : ∀ n, (k n).p = r) (hl : ∀ n, (l n).p = s)
    (gk : Tendsto (fun n => (k n).scale) atTop atTop)
    (gl : Tendsto (fun n => (l n).scale) atTop atTop) :
    Tendsto (fun n => inner ℂ (h.R i j) (h.R (k n) (l n))) atTop (𝓝 0) := by
  simp_rw [h.inner_R]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (h.pair_decay _ _ hk hl gk gl)

omit [IsProbabilityMeasure μ] in
private theorem small {v : ℕ → Lp ℂ 2 μ} {c : ℝ} {a : ℕ → ℝ}
    (b : ∀ n, ‖v n‖^2 ≤ c) (t : Tendsto a atTop atTop) :
    Tendsto (fun n => (a n : ℂ)⁻¹ • v n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := Real.sqrt c)).div_atTop t)
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with n hn
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,mul_comm,
    ←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le (b n)) hn.le

def driftU (i j : Mode) : Lp ℂ 2 μ :=
  ((order i*order j:ℝ):ℂ) • h.U2 (i.join j)
def E (i j : Mode) : Lp ℂ 2 μ :=
  (((i.scale*j.scale:ℝ):ℂ)⁻¹ • h.AA i.up j.up) -
    ((i.scale:ℂ)⁻¹ • h.AM i.up j) - ((j.scale:ℂ)⁻¹ • h.AM j.up i) +
    (((i.scale*j.scale:ℝ):ℂ)⁻¹ • h.driftU i j)

theorem E_decay {i j : ℕ → Mode} {p q : ℕ} {a : Mode}
    (hi : ∀ n, (i n).p = p) (hj : ∀ n, (j n).p = q)
    (e : ∀ n, (i n).join (j n) = a)
    (gi : Tendsto (fun n => (i n).scale) atTop atTop)
    (gj : Tendsto (fun n => (j n).scale) atTop atTop) :
    Tendsto (fun n => h.E (i n) (j n)) atTop (𝓝 0) := by
  have z := tendsto_atTop_mono
    (fun n => le_mul_of_one_le_right (i n).scale_pos.le (j n).one_le_scale) gi
  have aa := small (v := fun n => h.AA (i n).up (j n).up)
    (c := o.moment μ ((p+1+(q+1))+(p+1+(q+1))))
    (by intro n; rw [h.AA_bound,←hi n,←hj n]; exact le_rfl) z
  have u := small (v := fun n => h.AM (i n).up (j n))
    (c := o.diagCost μ d (p+1+(p+1)) q) (by intro n; rw [←hi n,←hj n]; exact h.AM_bound ..) gi
  have v := small (v := fun n => h.AM (j n).up (i n))
    (c := o.diagCost μ d (q+1+(q+1)) p) (by intro n; rw [←hi n,←hj n]; exact h.AM_bound ..) gj
  have w := small (v := fun n => h.driftU (i n) (j n))
    (c := ‖(((2*p+2:ℝ)*(2*q+2:ℝ):ℝ):ℂ) • h.U2 a‖^2)
    (by intro n; simp [driftU,order,e,hi,hj]) z
  simpa only [sub_zero,add_zero,E] using ((aa.sub u).sub v).add w

end Moments
#print axioms Moments.E_decay
#print axioms Moments.R_decay
end KiwiLean.S0005.Axis
