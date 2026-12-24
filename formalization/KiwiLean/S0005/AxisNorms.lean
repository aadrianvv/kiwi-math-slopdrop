import KiwiLean.S0005.Axis

/-! S0005. Norm estimates for scalar directions. All three angular
weights have absolute value at most one. -/
noncomputable section
namespace KiwiLean.S0005.Axis
open MeasureTheory Mode
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {o : Data Ω} {d : ℕ}

namespace Data

def moment (o : Data Ω) (μ : Measure Ω) (m : ℕ) := ∫ ω, o.R ω ^ m ∂μ
def diag (o : Data Ω) (μ : Measure Ω) (d m : ℕ) (i : Mode) :=
  ∫ ω, o.R ω ^ m * ‖o.M d i ω‖^2 ∂μ

omit [MeasurableSpace Ω] in
theorem norm_A (i : Mode) {ω : Ω} (hr : 0 ≤ o.R ω) : ‖o.A i ω‖ = o.R ω ^ i.p := by
  simp [A,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

omit [MeasurableSpace Ω] in
theorem norm_endpoint (t : Test) (i : Mode) {ω : Ω} (hr : 0 ≤ o.R ω) (hx : |o.x ω| ≤ 1) :
    ‖o.endpoint t i ω‖ ≤ o.R ω ^ i.p := by
  rw [endpoint,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_A _ hr]
  exact mul_le_of_le_one_left (by positivity) (t.bound hx)

end Data

namespace Regular
variable (h : Regular μ o)
include h

theorem moment_nonneg (m : ℕ) : 0 ≤ o.moment μ m :=
  integral_nonneg_of_ae (h.radius.mono (fun _ e => pow_nonneg e _))

theorem diag_nonneg (d m : ℕ) (i : Mode) : 0 ≤ o.diag μ d m i :=
  integral_nonneg_of_ae (h.radius.mono (fun _ e => mul_nonneg (pow_nonneg e _) (sq_nonneg _)))

theorem D_bar (d : ℕ) (i : Mode) :
    ∀ᵐ ω ∂μ, o.D d i.bar ω = star (o.D d i ω) := by
  filter_upwards [h.conjU i,h.conjV i,h.conjW i] with ω u v w
  simp only [Data.D,lap,u,v,w]
  simp [order,bar]

theorem M_bar (d : ℕ) (i : Mode) :
    ∀ᵐ ω ∂μ, o.M d i.bar ω = star (o.M d i ω) := by
  filter_upwards [h.D_bar d i] with ω e
  simp [Data.M,←bar_up,Data.A_bar,e]

theorem bracket_bar (i j : Mode) :
    ∀ᵐ ω ∂μ, o.bracket i.bar j.bar ω = star (o.bracket i j ω) := by
  filter_upwards [h.conjU (i.join j),h.conjW (i.join j)] with ω u w
  simp only [Data.bracket,join_bar,u,w]
  simp [link,grad,order,bar,scale]

theorem residual_bar (d : ℕ) (i j : Mode) :
    ∀ᵐ ω ∂μ, o.residual d i.bar j.bar ω = star (o.residual d i j ω) := by
  filter_upwards [h.M_bar d i,h.M_bar d j,h.bracket_bar i j] with ω a b c
  simp [Data.residual,a,b,c]

theorem A_mem (i : Mode) : MemLp (o.A i) 4 μ := by
  simpa only [show o.endpoint .one i = o.A i from funext (o.endpoint_one i)] using h.terminal .one i

theorem D_mem (d : ℕ) (i : Mode) : MemLp (o.D d i) 4 μ := by
  unfold Data.D lap
  simp only [div_eq_mul_inv]
  exact ((((h.occU i).const_mul _).sub ((h.occV i).const_mul _)).sub
    ((h.occW i).const_mul _)).mul_const _

theorem M_mem (d : ℕ) (i : Mode) : MemLp (o.M d i) 4 μ := by
  unfold Data.M
  simp only [div_eq_mul_inv]
  exact ((h.A_mem i.up).sub (h.D_mem d i)).mul_const _

theorem bracket_mem (i j : Mode) : MemLp (o.bracket i j) 4 μ := by
  unfold Data.bracket link grad
  simp only [div_eq_mul_inv]
  exact (((h.occU _).const_mul _).sub ((h.occW _).const_mul _)).mul_const _

omit h in
theorem fourth_mul {f g : Ω → ℂ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun ω => f ω * g ω) 2 μ := by
  have : ENNReal.HolderTriple 4 4 2 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  exact hf.mul hg

theorem diag_eq (d m : ℕ) (i : Mode) :
    o.diag μ d m i = ‖o.second μ d .one (radial m) i i.bar‖ := by
  have eq : o.second μ d .one (radial m) i i.bar = (o.diag μ d m i : ℂ) := by
    rw [Data.second,Data.diag,←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [h.M_bar d i] with ω hi
    rw [hi,mul_assoc,Complex.star_def,Complex.mul_conj,Complex.sq_norm,Complex.ofReal_mul,
      Complex.ofReal_pow]
    simp [Data.A,radial]
  rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.diag_nonneg ..)]

variable [IsProbabilityMeasure μ]

theorem residual_mem (d : ℕ) (i j : Mode) : MemLp (o.residual d i j) 2 μ :=
  (fourth_mul (h.M_mem d i) (h.M_mem d j)).sub
    ((h.bracket_mem i j).mono_exponent (by norm_num : (2:ENNReal) ≤ 4))

theorem second_int (d : ℕ) (t : Test) (a i j : Mode) :
    Integrable (fun ω => o.endpoint t a ω * o.M d i ω * o.M d j ω) μ := by
  simp_rw [mul_assoc]
  exact ((h.terminal t a).mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)).integrable_mul
    (fourth_mul (h.M_mem d i) (h.M_mem d j))

theorem moment_int (m : ℕ) : Integrable (fun ω => o.R ω ^ m) μ := by
  apply ((h.A_mem (radial m)).integrable (by norm_num)).norm.congr
  filter_upwards [h.radius] with ω hr
  exact Data.norm_A _ hr

theorem diag_int (d m : ℕ) (i : Mode) :
    Integrable (fun ω => o.R ω ^ m * ‖o.M d i ω‖^2) μ := by
  apply (h.second_int d .one (radial m) i i).norm.congr
  filter_upwards [h.radius] with ω hr
  rw [norm_mul,norm_mul,Data.endpoint_one,Data.norm_A _ hr,mul_assoc,sq]
  rfl

theorem mean_le (t : Test) (a : Mode) : ‖o.mean μ t a‖ ≤ o.moment μ a.p := by
  refine (norm_integral_le_integral_norm ..).trans ?_
  apply integral_mono_ae ((h.terminal t a).integrable (by norm_num)).norm (h.moment_int _)
  filter_upwards [h.radius,h.axis] with ω hr hx
  exact Data.norm_endpoint _ _ hr hx

theorem first_le (t : Test) (a i : Mode) : ‖o.first μ d t a i‖ ≤
    o.moment μ (a.p+a.p) + o.diag μ d 0 i := by
  refine (norm_integral_le_integral_norm ..).trans ?_
  rw [Data.moment,Data.diag,←integral_add (h.moment_int _) (h.diag_int _ _ _)]
  have l := (h.terminal t a).mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)
  have r := (h.M_mem d i).mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)
  apply integral_mono_ae (l.integrable_mul r).norm ((h.moment_int _).add (h.diag_int _ _ _))
  filter_upwards [h.radius,h.axis] with ω hr hx
  rw [Pi.add_apply,Pi.mul_apply,norm_mul,pow_zero,one_mul,pow_add]
  refine (mul_le_mul_of_nonneg_right (Data.norm_endpoint _ _ hr hx) (norm_nonneg _)).trans ?_
  nlinarith [sq_nonneg (o.R ω^a.p - ‖o.M d i ω‖)]

theorem second_le (t : Test) (a i j : Mode) : ‖o.second μ d t a i j‖ ≤
    o.diag μ d a.p i + o.diag μ d a.p j := by
  refine (norm_integral_le_integral_norm ..).trans ?_
  rw [Data.diag,Data.diag,←integral_add (h.diag_int _ _ _) (h.diag_int _ _ _)]
  apply integral_mono_ae (h.second_int ..).norm ((h.diag_int _ _ _).add (h.diag_int _ _ _))
  filter_upwards [h.radius,h.axis] with ω hr hx
  rw [Pi.add_apply,norm_mul,norm_mul,mul_assoc,←mul_add]
  refine mul_le_mul (Data.norm_endpoint _ _ hr hx) ?_ (by positivity) (by positivity)
  nlinarith [sq_nonneg (‖o.M d i ω‖ - ‖o.M d j ω‖)]

end Regular
#print axioms Regular.second_le
end KiwiLean.S0005.Axis
