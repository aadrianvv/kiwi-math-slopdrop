import KiwiLean.S0005.CutPass

/-! S0005. Concatenation of standardized path tests. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

def piece (a b : ℝ) (p : Curve) (r : ℝ) :=
  (Real.sqrt (b-a):ℂ)⁻¹ * (p (a+(b-a)*max 0 (min 1 r)) - p a)

def block (a b : ℝ) (A : Set Curve) : Set Curve := piece a b ⁻¹' A

theorem piece_meas (a b : ℝ) : Measurable (piece a b) := by
  apply Measurable.of_eval
  intro r
  exact measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))

theorem piece_cont {p : ℝ → ℂ} (hp : Continuous p) (a b : ℝ) : Continuous (piece a b p) := by
  unfold piece
  fun_prop

variable {a b c t : ℝ} {p : Curve} {A B : Set Curve}

theorem piece_history (W : ℝ → Ω → ℂ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (ω : Ω) :
    piece a b (history W 1 ω) = history (segment W a b) 1 ω := by
  funext r
  let t := max 0 (min 1 r)
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  have H : a+(b-a)*t ∈ Icc (0:ℝ) 1 :=
    ⟨add_nonneg ha (mul_nonneg (sub_nonneg.mpr hab) ht.1),
      by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ht.2)]⟩
  rw [piece,history_eval H,history_eval (s:=a) ⟨ha,hab.trans hb⟩]
  rfl

theorem piece_value (p : Curve) (hab : a < b) (ht : t ∈ Icc a b) :
    ∃ r ∈ Icc (0:ℝ) 1, p t - p a = (Real.sqrt (b-a):ℂ) * piece a b p r := by
  have hu : (t-a)/(b-a) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le),
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith [ht.2])⟩
  refine ⟨_,hu,?_⟩
  rw [piece,min_eq_right hu.2,max_eq_right hu.1,mul_div_cancel₀ _ (sub_pos.mpr hab).ne',
    add_sub_cancel,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (sub_pos.mpr hab)).ne')]

theorem piece_end (p : Curve) (hab : a < b) :
    p b - p a = (Real.sqrt (b-a):ℂ) * piece a b p 1 := by
  rw [piece,min_self,max_eq_right zero_le_one,mul_one,add_sub_cancel,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hab)).ne')]

theorem occurs_rewrite (W : ℝ → Ω → ℂ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (A : Set Curve) :
    history W 1 ⁻¹' block a b A = occurs W a b A := by
  ext ω
  simp only [block,occurs,mem_preimage,piece_history W ha hab hb]

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

structure Run (μ : Measure Ω) (W : ℝ → Ω → ℂ) (a b : ℝ) (A : Set Curve) (r : ℝ) : Prop where
  start : 0 ≤ a
  order : a < b
  stop : b ≤ 1
  meas : MeasurableSet A
  win : MeasurableSet[window W a b] (history W 1 ⁻¹' A)
  rate : mass μ W A = r

theorem run (h : Brownian μ W) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (m : MeasurableSet A) :
    Run μ W a b (block a b A) (mass μ W A) where
  start := ha
  order := hab
  stop := hb
  meas := piece_meas a b m
  win := by rw [occurs_rewrite W ha hab.le hb]; exact occurs_meas hab.le m
  rate := by rw [mass,occurs_rewrite W ha hab.le hb,occurs_mass h ha hab hb m]

theorem Run.seq (h : Brownian μ W) {x y : ℝ} (l : Run μ W a b A x) (r : Run μ W b c B y) :
    Run μ W a c (A ∩ B) (x*y) where
  start := l.start
  order := l.order.trans r.order
  stop := r.stop
  meas := l.meas.inter r.meas
  win := (win_mono W (Icc_subset_Icc le_rfl r.order.le) _ l.win).inter
    (win_mono W (Icc_subset_Icc l.order.le le_rfl) _ r.win)
  rate := by
    rw [←l.rate,←r.rate,mass,mass,mass,preimage_inter]
    exact real_indep (win_indep h l.start le_rfl r.start r.order r.stop) l.win r.win

#print axioms Run.seq
end KiwiLean.S0005.Cut
