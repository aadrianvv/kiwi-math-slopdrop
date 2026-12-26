import KiwiLean.R033.StationaryExteriorRestore
import KiwiLean.R033.MovingExteriorRatio
import KiwiLean.P4b.FBMExistence

/-! Any fixed continuous barrier with an exponential envelope at one
end has a limiting ratio to stationary zero-barrier survival. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem stationary_exterior_ratio_limit (G : PathLaw stationary) {l : ℕ → ℝ}
    (wide : ∀ n, l n ≤ reverseClock 0 1) (grow : Tendsto l atTop atBot)
    {D : ℝ} (dp : 0 ≤ D) {g : ℝ → ℝ} (cg : Continuous g)
    (band : ∀ t, t ≤ 0 → |g t| ≤ exteriorCap D t) :
    ∃ c : ℝ, Tendsto (fun n => stationaryExteriorPrice G (l n) g /
      stationaryExteriorPrice G (l n) 0) atTop (𝓝 c) := by
  obtain ⟨F⟩ := exists_fbm (1/2) (by constructor <;> norm_num)
  let K (n) := ⌈-l n / log 2⌉₊
  have cover (n) : reverseClock 0 (K n) ≤ l n := by
    have e := (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp (Nat.le_ceil (-l n / log 2))
    unfold reverseClock K
    linarith only [e]
  let Z := fun n => exteriorPrice F (l n) (K n) 0
  have zp (n) : 0 < Z n := reverseWindow_mass F (wide n) (cover n)
    continuous_const (fun _ _ => le_rfl)
  let h : C(ℝ,ℝ) := ⟨g,cg⟩
  let v := fun n w => exteriorPrice F (l n) (K n) (restoredWall G h w (exp (l n)))
  obtain ⟨C,cp,upper⟩ := exterior_ratio_upper
  let A := exp (C*D)
  have ap : 0 < A := exp_pos _
  let u := fun n w => (v n w / Z n) / A
  have mu (n) : Measurable (u n) :=
    ((stationary_exterior_restore F G (wide n) (cover n) h).1.div_const _).div_const _
  have bound (n) (w : G.Ω) (k : ℕ) (hw : w ∈ exteriorEnvelope G k) :
      ‖u n w‖ ≤ exp (C*k) := by
    have pos : 0 ≤ u n w := div_nonneg (div_nonneg measureReal_nonneg (zp n).le) ap.le
    rw [Real.norm_eq_abs,abs_of_nonneg pos]
    apply (div_le_iff₀ ap).mpr
    apply (div_le_iff₀ (zp n)).mpr
    rw [mul_comm _ A]
    unfold A
    rw [←exp_add,←mul_add]
    exact upper F (wide n) (cover n) (add_nonneg dp (Nat.cast_nonneg k)) _
      (restoredWall G h w _).continuous (fun t ht => (le_abs_self _).trans
        (restoredWall_band G (g:=h) band (exp_pos _).le (Nat.cast_nonneg k) hw t ht))
  have lim (w : G.Ω) (k : ℕ) (hw : w ∈ exteriorEnvelope G k) :
      ∃ c : ℝ, Tendsto (fun n => u n w) atTop (𝓝 c) := by
    have t : Tendsto (fun n => restoredWall G h w (exp (l n))) atTop (𝓝 (restoredWall G h w 0)) :=
      ((restoredWall_cont G h w).tendsto _).comp (tendsto_exp_atBot.comp grow)
    obtain ⟨_,small⟩ := moving_exterior_ratio_limit F wide cover grow
      (add_nonneg dp (Nat.cast_nonneg k)) t
      (fun _ => restoredWall_band G (g:=h) band (exp_pos _).le (Nat.cast_nonneg k) hw)
    exact ⟨_,small.div_const A⟩
  obtain ⟨_,avg⟩ := exterior_dominated F G cp u mu bound lim
  obtain ⟨_,_,ratio⟩ := exterior_stationary_ratio F G wide cover grow
  refine ⟨_,((avg.mul_const A).mul ratio).congr fun n => ?_⟩
  unfold u v
  rw [integral_div,integral_div,(stationary_exterior_restore F G (wide n) (cover n) h).2,
    div_mul_cancel₀ _ ap.ne',stationaryExteriorPrice_zero G (reverseWindow_lt (wide n)).le]
  change stationaryExteriorPrice G (l n) g / Z n * (Z n / _) = _
  rw [div_mul_div_cancel₀ (zp n).ne']

#print axioms stationary_exterior_ratio_limit
end KiwiLean.R033
