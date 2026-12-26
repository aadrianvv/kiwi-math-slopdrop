import KiwiLean.R033.BrownianHeight
/-! Genuine finite second moment and uniform price for a polynomial in
the actual Brownian primitive height. All block scales have the same
positive small-height probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

def heightMajor (c:ℝ)(m:ℕ)(h:ℝ):ℝ:=c*(1+h^m)
theorem height_power_major {K D z:ℝ} (_k0:0≤K)(d0:0≤D)(z0:0≤z):
    (1+(sqrt 2*z+D))^K ≤ heightMajor ((1+sqrt 2+D)^⌈K⌉₊) ⌈K⌉₊ z:=by
  let m:=⌈K⌉₊
  let a:=1+sqrt 2+D
  have a0:0≤a:=by dsimp only [a];positivity
  have base1:1≤1+(sqrt 2*z+D):=by linarith only [mul_nonneg (sqrt_nonneg 2) z0,d0]
  have first:(1+(sqrt 2*z+D))^K ≤ (1+(sqrt 2*z+D))^m:=by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le base1 (Nat.le_ceil _)
  apply first.trans
  change _ ≤ a^m*(1+z^m)
  by_cases zb:z≤1
  · have bm:1+(sqrt 2*z+D)≤a:=by dsimp only [a];nlinarith only [mul_nonneg (sqrt_nonneg 2) (sub_nonneg.mpr zb)]
    exact (pow_le_pow_left₀ (by linarith only [base1]) bm _).trans (le_mul_of_one_le_right (pow_nonneg a0 _) (by linarith only [pow_nonneg z0 m]))
  · have z1:1≤z:=le_of_not_ge zb
    have bm:1+(sqrt 2*z+D)≤a*z:=by dsimp only [a];nlinarith only [z1,mul_nonneg d0 (sub_nonneg.mpr z1)]
    calc _ ≤ (a*z)^m:=pow_le_pow_left₀ (by linarith only [base1]) bm _
         _ = a^m*z^m:=mul_pow .. 
         _ ≤ _ :=mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg a0 _)

theorem physical_height_price (F:FBM (1/2))(c:ℝ)(m:ℕ):
    ∃C:ℝ,0<C ∧ ∀q:ℝ,0<q→
    Integrable (fun w=>(heightMajor c m (blockHeight F q w))^2) F.μ ∧
    (∫w,(heightMajor c m (blockHeight F q w))^2 ∂F.μ)≤C:=by
  let M:=∫w,‖F.block 1 w‖^(2*m) ∂F.μ
  let C:=1+2*c^2*(1+M)
  have m0:0≤M:=integral_nonneg (fun _=>by positivity)
  have cpos:0<C:=by dsimp only [C];positivity
  refine ⟨C,cpos,?_⟩
  intro q pos
  let h:=blockHeight F q
  obtain ⟨J,E⟩:=blockHeight_moment F pos (2*m)
  let a:=fun w=>2*c^2*(1+h w^(2*m))
  have A:Integrable a F.μ:=((integrable_const 1).add J).const_mul _
  have B(w:F.Ω):(heightMajor c m (h w))^2≤a w:=by
    have Z:h w^(2*m)=(h w^m)^2:=by rw [Nat.mul_comm 2 m,pow_mul]
    dsimp only [heightMajor,a]
    rw [Z]
    nlinarith only [mul_nonneg (sq_nonneg c) (sq_nonneg (1-h w^m))]
  have mf:Measurable (fun w:F.Ω=>(heightMajor c m (h w))^2):=(measurable_const.mul (measurable_const.add ((blockHeight_meas F q).pow_const m))).pow_const 2
  have I:Integrable (fun w=>(heightMajor c m (h w))^2) F.μ:=A.mono' mf.aestronglyMeasurable (ae_of_all _ (fun w=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (heightMajor c m (h w)))];exact B w))
  refine ⟨I,(integral_mono I A B).trans ?_⟩
  change (∫w,2*c^2*(1+blockHeight F q w^(2*m)) ∂F.μ)≤_
  rw [integral_const_mul,integral_add (integrable_const 1) J,integral_const,E]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  dsimp only [C,M]
  linarith

theorem uniform_fresh_height (F:FBM (1/2)):
    ∃D d:ℝ,0≤D ∧ 0<d ∧ ∀{q:ℝ},0<q→F.μ.real {w|blockHeight F q w≤D}=d:=by
  obtain ⟨D,H⟩:=blockHeight_fresh_mass F
  let d:=F.μ.real {w|blockHeight F 1 w≤(D:ℝ)}
  have p:0<d:=H 1 (by norm_num)
  refine ⟨D,d,Nat.cast_nonneg _,p,?_⟩
  intro q pos
  have law:=(blockHeight_law F pos).trans (blockHeight_law F (by norm_num : (0:ℝ)<1)).symm
  have eq:=congrArg (fun μ:Measure ℝ=>μ (Iic (D:ℝ))) law
  rw [Measure.map_apply (blockHeight_meas F q) measurableSet_Iic,Measure.map_apply (blockHeight_meas F 1) measurableSet_Iic] at eq
  exact congrArg ENNReal.toReal eq
#print axioms height_power_major
#print axioms physical_height_price
#print axioms uniform_fresh_height
end KiwiLean.R033
