import KiwiLean.S0005.CutWindows
import KiwiLean.S0005.CutStopping

/-! # The whole path is determined by increments away from time zero -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory ProbabilityTheory Set Filter Topology
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

def offset (n : ℕ) : ℝ := 1/((n:ℝ)+2)

theorem offset_pos (n : ℕ) : 0 < offset n := by unfold offset; positivity
theorem offset_lt (n : ℕ) : offset n < 1 := by
  unfold offset
  exact (div_lt_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])

theorem offset_limit : Tendsto offset atTop (𝓝 0) := by
  unfold offset
  simp only [one_div]
  exact
    (tendsto_atTop_add_const_right _ (2:ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop

@[instance_reducible] def laterIncrements (W : ℝ → Ω → ℂ) : MeasurableSpace Ω :=
  ⨆ n, window W (offset n) 1

theorem inc_mono (W : ℝ → Ω → ℂ) : Monotone fun n => window W (offset n) 1 := by
  intro i j ij
  apply win_mono
  apply Icc_subset_Icc _ le_rfl
  unfold offset
  gcongr

def delayed (W : ℝ → Ω → ℂ) (n : ℕ) (u : ℝ) (ω : Ω) :=
  W (max (offset n) (min 1 u)) ω - W (offset n) ω

theorem delayed_meas (W : ℝ → Ω → ℂ) (n : ℕ) (u : ℝ) :
    Measurable[laterIncrements W] (delayed W n u) := by
  have g : max (offset n) (min 1 u) ∈ Icc (offset n) 1 :=
    ⟨le_max_left ..,max_le (offset_lt n).le (min_le_left ..)⟩
  exact (win_diff (W:=W) g ⟨le_rfl,(offset_lt n).le⟩).mono
    (le_iSup (fun j => window W (offset j) 1) n) le_rfl

def observed (W : ℝ → Ω → ℂ) (ω : Ω) (u : ℝ) : ℂ :=
  (limsup (fun n => (delayed W n u ω).re) atTop : ℝ) +
    (limsup (fun n => (delayed W n u ω).im) atTop : ℝ) * Complex.I

theorem observed_meas (W : ℝ → Ω → ℂ) :
    Measurable[laterIncrements W] (observed W) := by
  let := laterIncrements W
  apply Measurable.of_eval
  intro u
  have a := Measurable.limsup (fun n => Complex.continuous_re.measurable.comp (delayed_meas W n u))
  have b := Measurable.limsup (fun n => Complex.continuous_im.measurable.comp (delayed_meas W n u))
  exact (Complex.continuous_ofReal.measurable.comp a).add
    ((Complex.continuous_ofReal.measurable.comp b).mul measurable_const)

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem observed_eq (h : Brownian μ W) : observed W =ᵐ[μ] history W 1 := by
  filter_upwards [h.continuous,h.start] with ω c z
  funext u
  have p := c (x:=0) ⟨le_rfl,zero_le_one⟩
  have q := c (x:=max 0 (min 1 u)) ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  have cv : Tendsto (fun n => delayed W n u ω) atTop (𝓝 (history W 1 ω u)) := by
    have d := p.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      offset_limit (Eventually.of_forall fun n => ⟨(offset_pos n).le,(offset_lt n).le⟩))
    have e := q.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (offset_limit.max tendsto_const_nhds)
      (Eventually.of_forall fun n => ⟨(offset_pos n).le.trans (le_max_left ..),max_le (offset_lt n).le (min_le_left ..)⟩))
    simpa only [delayed,history,Function.comp_def,z,sub_zero] using e.sub d
  unfold observed
  have er := (Complex.continuous_re.continuousAt.tendsto.comp cv).limsup_eq
  have ei := (Complex.continuous_im.continuousAt.tendsto.comp cv).limsup_eq
  simp only [Function.comp_def] at er ei
  rw [er,ei,Complex.re_add_im]

#print axioms observed_eq
end KiwiLean.S0005.Cut
