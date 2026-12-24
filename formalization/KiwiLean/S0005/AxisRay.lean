import KiwiLean.S0005.AxisGrowth

/-! # Gaussian integrability of radial lifts and their directional derivatives -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace
set_option autoImplicit false

variable {d : ℕ}

def ray (z : Space d) (r : ℝ) (v : Space d) := z + r • v

theorem grow_radius (z : Space d) : Growth (fun r v => (‖ray z r v‖:ℂ)) := by
  refine ⟨by unfold Function.uncurry ray; fun_prop,fun T h => ⟨‖z‖+T,1,by positivity,?_⟩⟩
  intro r hr v
  rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),pow_one,ray]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_of_nonneg hr.1,envelope]
  nlinarith [norm_nonneg v,norm_nonneg z,hr.2,mul_nonneg (norm_nonneg z) (norm_nonneg v)]

theorem grow_proj (z a : Space d) : Growth (fun r v => (proj a (ray z r v):ℂ)) := by
  apply Growth.bounded (C := ‖a‖)
  · unfold Function.uncurry proj ray; fun_prop
  intro r v
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact proj_bound _ _

theorem grow_tangent (z e a : Space d) : Growth (fun r v => (tangent e a (ray z r v):ℂ)) := by
  simp only [tangent,Complex.ofReal_sub,Complex.ofReal_mul]
  exact (Growth.const _).sub ((grow_proj z e).mul (grow_proj z a))

theorem grow_wave (z e : Space d) (k : ℤ) :
    Growth (fun r v => wave k (proj e (ray z r v))) := by
  apply Growth.bounded (C := 1)
  · unfold Function.uncurry wave proj ray; fun_prop
  exact fun _ _ => (wave_norm ..).le

theorem grow_val (z e : Space d) (i : Mode) : Growth (fun r v => val e i (ray z r v)) :=
  ((grow_radius z).pow _).mul (grow_wave z e _)

theorem grow_linear (z e a : Space d) (i : Mode) :
    Growth (fun r v => linear e i a (ray z r v)) :=
  ((Growth.const _).mul (grow_proj z a)).add ((Growth.const _).mul (grow_tangent z e a))

theorem grow_first (z e a : Space d) (i : Mode) :
    Growth (fun r v => first e i a (ray z r v)) :=
  (((grow_radius z).pow _).mul (grow_wave z e _)).mul (grow_linear z e a i)

theorem grow_variation (z e a : Space d) (i : Mode) :
    Growth (fun r v => variation e i a (ray z r v)) := by
  simp only [variation,Complex.ofReal_add,Complex.ofReal_mul]
  exact ((Growth.const _).mul (grow_tangent z a a)).sub ((Growth.const _).mul
    (((grow_tangent z e a).mul (grow_proj z a)).add ((grow_proj z e).mul (grow_tangent z a a))))

theorem grow_second (z e a : Space d) (i : Mode) :
    Growth (fun r v => second e i a (ray z r v)) :=
  (grow_val z e i).mul ((((grow_linear z e a i).sub (grow_proj z a)).mul
    (grow_linear z e a i)).add (grow_variation z e a i))

theorem grow_coord (j : Fin d) : Growth (fun _ (v : Space d) => (v j:ℂ)) := by
  refine ⟨by unfold Function.uncurry; fun_prop,fun _ _ => ⟨1,1,by norm_num,?_⟩⟩
  intro r _ v
  rw [one_mul,pow_one,Complex.norm_real]
  exact (PiLp.norm_apply_le v j).trans (le_add_of_nonneg_left zero_le_one)

theorem grow_time : Growth (N := d) (fun r _ => (r:ℂ)) := by
  refine ⟨by unfold Function.uncurry; fun_prop,fun T h => ⟨T,0,h,?_⟩⟩
  intro r hr v
  simpa [Real.norm_of_nonneg hr.1] using hr.2

#print axioms grow_second
end KiwiLean.S0005.Axis.Polar
