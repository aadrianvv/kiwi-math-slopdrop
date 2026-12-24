import KiwiLean.S0005.ModeL2

/-! S0005. Recover every radial level from the previous one using
angular frequencies that diverge in opposite directions and add to
the desired frequency. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Mode Filter Topology
set_option autoImplicit false

namespace Mode

def high (k : ℤ) (n : ℕ) : Mode := ⟨0,k+k.natAbs+n+1⟩
def low (p : ℕ) (k : ℤ) (n : ℕ) : Mode := ⟨p,-((k.natAbs:ℤ)+n+1)⟩

theorem high_low (p : ℕ) (k : ℤ) (n : ℕ) :
    (high k n).join (low p k n) = ⟨p+1,k⟩ := by
  simp [Mode.join,high,low]

theorem high_scale (k : ℤ) (n : ℕ) : (high k n).scale = ((high k n).k : ℝ) ∧
    (n:ℝ)+1 ≤ ((high k n).k : ℝ) := by
  have b : (n:ℝ)+1 ≤ ((high k n).k : ℝ) := by
    exact_mod_cast (show (n:ℤ)+1 ≤ (high k n).k by unfold high; dsimp; omega)
  exact ⟨by rw [scale,abs_of_pos (by linarith),max_eq_right (by linarith)],b⟩

theorem low_scale (p : ℕ) (k : ℤ) (n : ℕ) : (low p k n).scale = -((low p k n).k : ℝ) ∧
    (n:ℝ)+1 ≤ -((low p k n).k : ℝ) := by
  have b : (n:ℝ)+1 ≤ -((low p k n).k : ℝ) := by
    exact_mod_cast (show (n:ℤ)+1 ≤ -(low p k n).k by simp [low])
  exact ⟨by rw [scale,abs_of_neg (by linarith),max_eq_right (by linarith)],b⟩

theorem high_grows (k : ℤ) : Tendsto (fun n => (high k n).scale) atTop atTop := by
  refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
  intro n
  rw [(high_scale k n).1]
  linarith [(high_scale k n).2]

theorem low_grows (p : ℕ) (k : ℤ) : Tendsto (fun n => (low p k n).scale) atTop atTop := by
  refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
  intro n
  rw [(low_scale p k n).1]
  linarith [(low_scale p k n).2]

theorem high_link (p : ℕ) (k : ℤ) (n : ℕ) : 1 ≤ (high k n).link (low p k n) := by
  rw [link,one_le_div (mul_pos (high k n).scale_pos (low p k n).scale_pos),grad,
    (high_scale k n).1,(low_scale p k n).1,mul_neg,sub_eq_add_neg,add_comm]
  exact le_add_of_nonneg_right (by positivity)

end Mode

namespace DynkinMoments
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {o : Observations Ω}
    {g : Ω → Y} (h : DynkinMoments μ o)

omit [IsProbabilityMeasure μ] in
private theorem div_decay {v : ℕ → Lp ℂ 2 μ} {c : ℝ} {d : ℕ → ℝ}
    (b : ∀ n, ‖v n‖^2 ≤ c) (t : Tendsto d atTop atTop) :
    Tendsto (fun n => (d n : ℂ)⁻¹ • v n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := Real.sqrt c)).div_atTop t)
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with n hn
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,mul_comm,
    ←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le (b n)) hn.le

def E (i j : Mode) : Lp ℂ 2 μ :=
  (((i.scale * i.link j * j.scale : ℝ) : ℂ)⁻¹ • h.AA i.up j.up) -
  (((i.scale * i.link j : ℝ) : ℂ)⁻¹ • h.AM i.up j) -
  (((j.scale * i.link j : ℝ) : ℂ)⁻¹ • h.AM j.up i)

theorem E_decay {i j : ℕ → Mode} {p q : ℕ}
    (hi : ∀ n, (i n).p = p) (hj : ∀ n, (j n).p = q)
    (link : ∀ n, 1 ≤ (i n).link (j n))
    (gi : Tendsto (fun n => (i n).scale) atTop atTop)
    (gj : Tendsto (fun n => (j n).scale) atTop atTop) :
    Tendsto (fun n => h.E (i n) (j n)) atTop (𝓝 0) := by
  have x := tendsto_atTop_mono (fun n => le_mul_of_one_le_right (i n).scale_pos.le (link n)) gi
  have y := tendsto_atTop_mono (fun n => le_mul_of_one_le_right (j n).scale_pos.le (link n)) gj
  have z := tendsto_atTop_mono (fun n => le_mul_of_one_le_right
    (mul_nonneg (i n).scale_pos.le (zero_le_one.trans (link n))) (j n).one_le_scale) x
  have aa := div_decay (v := fun n => h.AA (i n).up (j n).up)
    (c := o.radialMoment μ ((p+1+(q+1))+(p+1+(q+1))))
    (by intro n; rw [h.AA_bound,←hi n,←hj n]; exact le_rfl) z
  have a := div_decay (v := fun n => h.AM (i n).up (j n))
    (c := o.diagCost μ (p+1+(p+1)) q) (by intro n; rw [←hi n,←hj n]; exact h.AM_bound ..) x
  have b := div_decay (v := fun n => h.AM (j n).up (i n))
    (c := o.diagCost μ (q+1+(q+1)) p) (by intro n; rw [←hi n,←hj n]; exact h.AM_bound ..) y
  simpa only [sub_zero,E] using (aa.sub a).sub b

theorem seen (i j : Mode) (link : 1 ≤ i.link j)
    (si : Recoverable μ g (o.U i)) (sj : Recoverable μ g (o.U j)) :
    Recoverable μ g (fun ω => o.U (i.join j) ω + h.R i j ω + h.E i j ω) := by
  let d : ℂ := ((i.scale * i.link j * j.scale : ℝ) : ℂ)⁻¹
  let u : ℂ := ((i.scale * i.link j : ℝ) : ℂ)⁻¹
  let v : ℂ := ((j.scale * i.link j : ℝ) : ℂ)⁻¹
  apply ((Recoverable.const (d*i.lap*j.lap)).mul (si.mul sj)).congr
  filter_upwards [h.R_ae i j,h.AA_ae i.up j.up,h.AM_ae i.up j,h.AM_ae j.up i,
    Lp.coeFn_sub (d • h.AA i.up j.up - u • h.AM i.up j) (v • h.AM j.up i),
    Lp.coeFn_sub (d • h.AA i.up j.up) (u • h.AM i.up j),
    Lp.coeFn_smul d (h.AA i.up j.up),Lp.coeFn_smul u (h.AM i.up j),
    Lp.coeFn_smul v (h.AM j.up i)] with ω r aa a b e f x y z
  change _ = _ + _ + (d • h.AA i.up j.up - u • h.AM i.up j - v • h.AM j.up i) ω
  rw [e,Pi.sub_apply,f,Pi.sub_apply,x,y,z,r]
  simp only [Pi.smul_apply,smul_eq_mul,aa,a,b,d,u,v,Complex.ofReal_mul,
    Observations.residual,Observations.M]
  have ni : (i.scale : ℂ) ≠ 0 := by exact_mod_cast i.scale_pos.ne'
  have nj : (j.scale : ℂ) ≠ 0 := by exact_mod_cast j.scale_pos.ne'
  have nl : (i.link j : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le link).ne'
  field_simp
  ring

include h in
theorem recover (base : ∀ k : ℤ, Recoverable μ g (o.U ⟨0,k⟩)) (i : Mode) :
    Recoverable μ g (o.U i) := by
  obtain ⟨p,k⟩ := i
  induction p generalizing k with
  | zero => exact base _
  | succ p ih =>
    have u : ∀ n, (high k n).p = 0 := fun _ => rfl
    have v : ∀ n, (low p k n).p = p := fun _ => rfl
    refine Recoverable.average (fun n => h.R (high k n) (low p k n))
      (fun n => h.E (high k n) (low p k n)) (o.pairCost μ 0 p 0 p)
      (fun n => h.R_bound _ _ (high_link p k n))
      (fun n => h.R_decay _ _ (high_link p k n) u v (high_link p k) (high_grows k) (low_grows p k))
      (h.E_decay u v (high_link p k) (high_grows k) (low_grows p k)) ?_
    intro n
    have t := h.seen (high k n) (low p k n) (high_link p k n) (base _) (ih _)
    rw [high_low] at t
    exact t

end DynkinMoments
#print axioms DynkinMoments.recover
end KiwiLean.S0005
