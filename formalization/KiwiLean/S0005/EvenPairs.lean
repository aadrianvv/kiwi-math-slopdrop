import KiwiLean.S0005.ModeRecovery

/-! S0005. The extra frequencies in a cosine product escape to
infinity. Their weighted occupation integrals vanish in L². -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Mode Filter Topology
set_option autoImplicit false

theorem Mode.bar_grows {i : ℕ → Mode}
    (gi : Tendsto (fun n => (i n).scale) atTop atTop) :
    Tendsto (fun n => (i n).bar.scale) atTop atTop := by simpa

theorem Mode.difference_grows (p : ℕ) (k : ℤ) :
    Tendsto (fun n => ((high k n).join (low p k n).bar).scale) atTop atTop := by
  refine tendsto_atTop_mono ?_ (high_grows k)
  intro n
  apply le_trans _ (abs_le_scale _)
  rw [(high_scale k n).1,Mode.join,Mode.bar,Int.cast_add,Int.cast_neg]
  exact le_trans (by linarith [(low_scale p k n).2]) (le_abs_self _)

namespace DynkinMoments
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {o : Observations Ω} (h : DynkinMoments μ o)

def uL (i : Mode) : Lp ℂ 2 μ :=
  ((h.occupation i).mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)).toLp _

theorem uL_ae (i : Mode) : ⇑(h.uL i) =ᵐ[μ] o.U i := MemLp.coeFn_toLp _

theorem lap_uL (i : Mode) :
    (i.lap : ℂ) • h.uL i = h.AA unit i.up - (i.scale : ℂ) • h.AM unit i := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (i.lap:ℂ) (h.uL i),
    Lp.coeFn_sub (h.AA unit i.up) ((i.scale:ℂ) • h.AM unit i),
    Lp.coeFn_smul (i.scale:ℂ) (h.AM unit i),
    h.uL_ae i,h.AA_ae unit i.up,h.AM_ae unit i] with ω x y z u a m
  rw [x,y,Pi.smul_apply,Pi.sub_apply,z,Pi.smul_apply,smul_eq_mul,smul_eq_mul,u,a,m,
    show o.A unit ω = 1 from unit_H _,one_mul,one_mul,Observations.M]
  have ni : (i.scale : ℂ) ≠ 0 := by exact_mod_cast i.scale_pos.ne'
  field_simp
  ring

theorem uL_decay {i : ℕ → Mode} {p : ℕ} (hi : ∀ n, (i n).p = p)
    (gi : Tendsto (fun n => (i n).scale) atTop atTop) :
    Tendsto (fun n => h.uL (i n)) atTop (𝓝 0) := by
  let c := Real.sqrt (o.radialMoment μ ((p+1)+(p+1)))
  let d := Real.sqrt (o.diagCost μ 0 p)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := 4 * (c+d))).div_atTop gi)
  filter_upwards [gi.eventually (eventually_ge_atTop (2*(2*p+2:ℝ)))] with n large
  rw [←hi n] at large
  have b := norm_sub_le (h.AA unit (i n).up) (((i n).scale:ℂ) • h.AM unit (i n))
  rw [←h.lap_uL,norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (i n).scale_pos] at b
  have a : ‖h.AA unit (i n).up‖ ≤ c := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [h.AA_bound,←hi n]
    simp [unit,up]
  have m : ‖h.AM unit (i n)‖ ≤ d := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [←hi n]
    exact h.AM_bound ..
  have r := (mul_le_mul_of_nonneg_right ((i n).large_lap large) (norm_nonneg _)).trans b
  have w := mul_le_mul_of_nonneg_left m (i n).scale_pos.le
  have u := le_mul_of_one_le_left (show 0 ≤ c from Real.sqrt_nonneg _) (i n).one_le_scale
  rw [le_div_iff₀ (i n).scale_pos]
  apply le_of_mul_le_mul_right _ (i n).scale_pos
  linarith

def tailU (i j : Mode) : Lp ℂ 2 μ := (i.link j:ℂ) • h.uL (i.join j)

theorem tailU_ae (i j : Mode) : ⇑(h.tailU i j) =ᵐ[μ]
    fun ω => (i.link j:ℂ) * o.U (i.join j) ω := by
  filter_upwards [Lp.coeFn_smul (i.link j:ℂ) (h.uL (i.join j)),h.uL_ae (i.join j)] with ω e u
  rw [tailU,e,Pi.smul_apply,smul_eq_mul,u]

theorem tailU_decay {i j : ℕ → Mode} {p q : ℕ}
    (hi : ∀ n, (i n).p = p) (hj : ∀ n, (j n).p = q)
    (gd : Tendsto (fun n => ((i n).join (j n)).scale) atTop atTop) :
    Tendsto (fun n => h.tailU (i n) (j n)) atTop (𝓝 0) := by
  have a := h.uL_decay (i := fun n => (i n).join (j n)) (p := p+q+1)
    (by intro n; simp [Mode.join,hi,hj]) gd
  have e := (tendsto_const_nhds (x := cap p q)).mul (tendsto_zero_iff_norm_tendsto_zero.mp a)
  rw [mul_zero] at e
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ e
  intro n
  rw [tailU,norm_smul,Complex.norm_real,Real.norm_eq_abs,←hi n,←hj n]
  exact mul_le_mul_of_nonneg_right (link_le ..) (norm_nonneg _)

def rawR (i j : Mode) : Lp ℂ 2 μ := (h.residual_mem i j).toLp _
def rawE (i j : Mode) : Lp ℂ 2 μ :=
  (((i.scale*j.scale:ℝ):ℂ)⁻¹ • h.AA i.up j.up) -
    ((i.scale:ℂ)⁻¹ • h.AM i.up j) - ((j.scale:ℂ)⁻¹ • h.AM j.up i)

theorem rawR_ae (i j : Mode) : ⇑(h.rawR i j) =ᵐ[μ] o.residual i j :=
  MemLp.coeFn_toLp _

theorem rawR_inner (i j k l : Mode) :
    inner ℂ (h.rawR i j) (h.rawR k l) = o.pair μ i.bar j.bar k l := by
  rw [L2.inner_def,Observations.pair]
  apply integral_congr_ae
  filter_upwards [h.rawR_ae i j,h.rawR_ae k l,h.residual_bar i j] with ω a b c
  rw [a,b,c,RCLike.inner_apply,Complex.star_def,mul_comm]

theorem rawR_bound (i j : Mode) :
    ‖h.rawR i j‖ ≤ Real.sqrt (o.pairCost μ i.p j.p i.p j.p) := by
  have b := h.pair_bound i.bar j.bar i j
  rw [←h.rawR_inner,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at b
  exact Real.le_sqrt_of_sq_le b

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

theorem rawE_decay {i j : ℕ → Mode} {p q : ℕ}
    (hi : ∀ n, (i n).p = p) (hj : ∀ n, (j n).p = q)
    (gi : Tendsto (fun n => (i n).scale) atTop atTop)
    (gj : Tendsto (fun n => (j n).scale) atTop atTop) :
    Tendsto (fun n => h.rawE (i n) (j n)) atTop (𝓝 0) := by
  have z := tendsto_atTop_mono
    (fun n => le_mul_of_one_le_right (i n).scale_pos.le (j n).one_le_scale) gi
  have aa := small (v := fun n => h.AA (i n).up (j n).up)
    (c := o.radialMoment μ ((p+1+(q+1))+(p+1+(q+1))))
    (by intro n; rw [h.AA_bound,←hi n,←hj n]; exact le_rfl) z
  have a := small (v := fun n => h.AM (i n).up (j n))
    (c := o.diagCost μ (p+1+(p+1)) q) (by intro n; rw [←hi n,←hj n]; exact h.AM_bound ..) gi
  have b := small (v := fun n => h.AM (j n).up (i n))
    (c := o.diagCost μ (q+1+(q+1)) p) (by intro n; rw [←hi n,←hj n]; exact h.AM_bound ..) gj
  simpa only [sub_zero,rawE] using (aa.sub a).sub b

def factor (i j : Mode) : ℂ := i.lap * j.lap / (i.scale * j.scale : ℂ)

theorem raw_identity (i j : Mode) :
    ∀ᵐ ω ∂μ, factor i j * (o.U i ω * o.U j ω) =
      (i.link j:ℂ) * o.U (i.join j) ω + h.rawR i j ω + h.rawE i j ω := by
  let d : ℂ := ((i.scale*j.scale:ℝ):ℂ)⁻¹
  let u := (i.scale:ℂ)⁻¹
  let v := (j.scale:ℂ)⁻¹
  filter_upwards [h.rawR_ae i j,h.AA_ae i.up j.up,h.AM_ae i.up j,h.AM_ae j.up i,
    Lp.coeFn_sub (d • h.AA i.up j.up - u • h.AM i.up j) (v • h.AM j.up i),
    Lp.coeFn_sub (d • h.AA i.up j.up) (u • h.AM i.up j),
    Lp.coeFn_smul d (h.AA i.up j.up),Lp.coeFn_smul u (h.AM i.up j),
    Lp.coeFn_smul v (h.AM j.up i)] with ω r aa a b e f x y z
  change _ = _ + _ + (d • h.AA i.up j.up - u • h.AM i.up j - v • h.AM j.up i) ω
  rw [e,Pi.sub_apply,f,Pi.sub_apply,x,y,z,r]
  simp only [Pi.smul_apply,smul_eq_mul,aa,a,b,d,u,v,Complex.ofReal_mul,
    Observations.residual,Observations.M,factor]
  have ni : (i.scale : ℂ) ≠ 0 := by exact_mod_cast i.scale_pos.ne'
  have nj : (j.scale : ℂ) ≠ 0 := by exact_mod_cast j.scale_pos.ne'
  field_simp
  ring

end DynkinMoments
#print axioms DynkinMoments.raw_identity
#print axioms DynkinMoments.tailU_decay
end KiwiLean.S0005
