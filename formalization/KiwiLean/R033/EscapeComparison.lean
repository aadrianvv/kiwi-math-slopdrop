import KiwiLean.R033.EscapeAlgebraicWall
import KiwiLean.R033.PhysicalTerminalRatio

/-! The two-ended power wall is bounded relative to the zero wall.
Its excess over a high exponential wall vanishes in relative mass,
uniformly in the physical width. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

def escapeEvent (F : FBM (1/2)) (h : ℕ) (p D : ℝ) :=
  physicalWall F h (escapeWindow h) (escapeCoat h p D)

theorem escape_power_price (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {p D : ℝ} (pp : 1 < p) (dn : 0 ≤ D) :
    ∃ U : ℝ, 0 < U ∧ ∀ {h : ℕ}, 2 ≤ h → ∀ η : ℝ,
      let V := Measure.pi fun _ : Fin 3 => W
      V.real (escapeEvent F h p D) ≤ U * V.real (symmetricFourEvent F h 0 η) := by
  obtain ⟨C,_,pay⟩ := physical_shell_comparison
  refine ⟨exp (C*∑'i:ℕ,shellPrice p D i),exp_pos _,?_⟩
  intro h wh η V
  have E : symmetricFourEvent F h 0 η = physicalWall F h (escapeWindow h) (fun _ => 0) := by
    simp only [symmetricFourEvent,escapeWindow,zero_mul]
  rw [E]
  apply pay F W ind noise wh _ (escapeWindow_nonempty h) (escapeWindow_band h)
    _ (fun _ => 0) (powerCoat_cont ..) continuous_const (fun _ _ => le_rfl) (log 2) (log ((h:ℝ)+2))
    (shellPrice p D) (shellPrice_nonneg dn p) (shellPrice_summable pp D)
  intro x _
  rw [zero_add]
  exact powerCoat_bound dn (zero_le_one.trans pp.le) _ _ _

theorem escape_excess_price (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {p D η ε : ℝ} (pp : 1 < p) (dn : 0 ≤ D) (hp : 0 < η) (ep : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {h : ℕ}, 2 ≤ h →
      let V := Measure.pi fun _ : Fin 3 => W
      V.real (escapeEvent F h p D \ symmetricFourEvent F h L η) ≤
        ε * V.real (symmetricFourEvent F h 0 η) := by
  obtain ⟨U,up,base⟩ := escape_power_price F W ind noise pp dn
  obtain ⟨C,_,pay⟩ := physical_shell_comparison
  let e := cutShellPrice p D
  have tail : Tendsto (fun J => exp (C*∑'i:ℕ,e J i)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,mul_zero,exp_zero] using
      (Real.continuous_exp.tendsto _).comp ((cutShellPrice_vanishes pp D).const_mul C)
  let δ := ε/U
  have dp : 0 < δ := div_pos ep up
  obtain ⟨J,cost⟩ := (tail.eventually_le_const (show 1 < 1+δ by linarith)).exists
  have en (i : ℕ) : 0 ≤ e J i := by
    unfold e cutShellPrice
    split
    · exact shellPrice_nonneg dn p _
    · exact le_rfl
  filter_upwards [eventually_ge_atTop (D*exp (η*((J:ℝ)+1)))] with L high
  have lp : 0 ≤ L := (mul_nonneg dn (exp_pos _).le).trans high
  intro h wh V
  let s := log 2
  let c := log ((h:ℝ)+2)
  let f := escapeCoat h p D
  let g := fun t => L * exp (-η * min (t-s) (c-t))
  let A := escapeEvent F h p D
  let B := symmetricFourEvent F h L η
  have cg : Continuous g := by unfold g; fun_prop
  have cf : Continuous f := powerCoat_cont ..
  have lower (x : ℝ) (_ : x ∈ escapeWindow h) : 0 ≤ min (f x) (g x) :=
    le_min (escapeCoat_nonneg h p dn x) (mul_nonneg lp (exp_pos _).le)
  have both : physicalWall F h (escapeWindow h) (fun x => min (f x) (g x)) = A ∩ B := by
    ext z
    constructor
    · intro hz
      exact ⟨fun i t ht => le_min_iff.mp (hz i t ht) |>.1,
        fun i t ht => le_min_iff.mp (hz i t ht) |>.2⟩
    exact fun hz i t ht => le_min (hz.1 i t ht) (hz.2 i t ht)
  have major (x : ℝ) (hx : x ∈ escapeWindow h) :
      f x ≤ min (f x) (g x) + e J (distanceZone x s) + e J (distanceZone x c) := by
    rcases le_total (f x) (g x) with q|q
    · rw [min_eq_left q]
      exact (le_add_of_nonneg_right (en _)).trans (le_add_of_nonneg_right (en _))
    rw [min_eq_right q]
    have eq : g x = expCoat s c η L x := by
      rw [expCoat,nearEnd,abs_of_nonneg (sub_nonneg.mpr hx.1),
        abs_of_nonpos (sub_nonpos.mpr hx.2),neg_sub]
    rw [eq]
    exact power_excess_bound dn (zero_le_one.trans pp.le) hp.le s c x J high
  have bound := pay F W ind noise wh _ (escapeWindow_nonempty h) (escapeWindow_band h) f
    (fun x => min (f x) (g x)) cf (cf.min cg) lower s c (e J) en
    (cutShellPrice_summable pp D J) major
  dsimp only at bound
  rw [both] at bound
  have cap : V.real (A ∩ B) ≤ V.real A := measureReal_mono inter_subset_left
  have step : V.real A ≤ (1+δ) * V.real (A ∩ B) :=
    bound.trans (mul_le_mul_of_nonneg_right cost measureReal_nonneg)
  have diff : V.real (A \ B) ≤ δ * V.real A := by
    have eq := measureReal_sdiff_add_inter (μ:=V) (s:=A)
      (show MeasurableSet B from symmetricFour_meas ..)
    linarith only [eq,step,mul_le_mul_of_nonneg_left cap dp.le]
  exact diff.trans ((mul_le_mul_of_nonneg_left (base wh η) dp.le).trans_eq
    (by unfold δ; rw [←mul_assoc,div_mul_cancel₀ _ up.ne']))

#print axioms escape_power_price
#print axioms escape_excess_price
end KiwiLean.R033
