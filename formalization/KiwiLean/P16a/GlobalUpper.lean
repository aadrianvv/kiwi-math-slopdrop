module

public import KiwiLean.P16a.CrossThin
public import KiwiLean.P16a.CrossScale
public import KiwiLean.P16a.CrossCompare
public import KiwiLean.P16a.CrossLift
public import KiwiLean.P16a.WindowPadding
public import KiwiLean.P16a.GlobalFactor
public import KiwiLean.P16a.GlobalSmall
public import KiwiLean.P16a.GlobalSubcritical
public import KiwiLean.P16a.TiltedUpper

/-! The global approximation for the least prescribed witness size. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Real Asymptotics
open scoped Nat.Prime

/-- The extra logarithm in the crossover is the logarithm of the ratio
of excesses. The target size is chosen before the input family. -/
theorem crossover_upper :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t →
      let L := log n
      let D := log t+log L-L/3
      10^8 ≤ D → D ≤ 0.18*L →
      (f (π n+t) n:ℝ) ≤ exp 20000 * globalScale n t * D := by
  filter_upwards [cross_thin,cross_scale,cross_compare,uniform_padding_cross]
    with n hthin hs hc hp t ht L D hD hDL
  let X := ⌊exp (L/3+D-100)⌋₊
  let M₀ := Tilted.reserve (L/3-D)
  let M₁ := Tilted.reserve (L/3-1.25*D)
  obtain ⟨hn,hx,hx',hπ,h₀,h₁,hm,hu,ht',hl₁,hl₀,hpad⟩ := hs t ht hD hDL
  obtain ⟨b,hb,hb',hcost,hbound⟩ := hc t ht hD hDL
  change 10^10*(M₀+M₁) ≤ t at hm
  have ha : CrossThin t X M₀ D (Cross.admissible false n X) := hthin t X false ht' hx hπ hD hDL hx' (by change 10^10*M₀ ≤ t; omega) hl₀
  have hz : CrossThin t X M₁ D (Cross.admissible true n X) := hthin t X true ht' hx hπ hD hDL hx' (by change 10^10*M₁ ≤ t; omega) hl₁
  refine le_trans (Nat.cast_le.mpr (hp _ b (Nat.le_add_right _ _) hb hb' ?_))
    ((Nat.floor_le (by positivity)).trans hbound)
  intro A hA hcard
  obtain ⟨F,hF,hgain,hsize⟩ := cross_lift hA hcard hn h₀ h₁ hD hm hu ht' hl₁ ha hz
  exact ⟨F,hF,lt_of_lt_of_le (Nat.add_lt_add_left hpad _) hgain,
    Nat.le_floor (hsize.trans hcost)⟩

theorem global_upper_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (n:ℝ)/2 →
      (f (π n+t) n:ℝ) ≤ C * globalScale n t * globalLoss n t := by
  obtain ⟨K,hK,hs⟩ := global_subcritical
  let C := 2*K + 1000*exp 11000 + 100*exp 20000 + 2*exp (10^10)
  refine ⟨C,by unfold C; positivity,?_⟩
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hs,global_loss,global_small,crossover_upper,tilted_upper,tilted_compare,
    hL.eventually_gt_atTop 0,hL.eventually (isLittleO_log_id_atTop.bound
      (by norm_num : (0:ℝ) < 1/200))] with n hsub hl hsmall hcross htilt hcomp hL' hj t ht ht'
  have htn : t ≤ n := Nat.cast_le.mp (ht'.trans (half_le_self (by positivity)))
  obtain ⟨hl₀,hp,hhi,hlo⟩ := hl t ht htn
  have hlp : 0 < globalLoss n t := by linarith
  change 0 < log n at hL'
  change ‖log (log n)‖ ≤ 1/200 * ‖log n‖ at hj
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hL'] at hj
  have hj' := (le_abs_self _).trans hj
  have dom (B : ℝ) (hB : B ≤ C) :
      B * globalScale n t * globalLoss n t ≤ C * globalScale n t * globalLoss n t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hp.le) hlp.le
  have lin (B : ℝ) (hb : 0 < B) (hB : 2*B ≤ C) :
      B * globalScale n t ≤ C * globalScale n t * globalLoss n t := by
    refine le_trans ?_ (dom _ hB)
    nlinarith only [mul_le_mul_of_nonneg_left hl₀ (mul_pos hb hp).le]
  have hc₁ : 0 < exp 11000 := exp_pos _
  have hc₂ : 0 < exp 20000 := exp_pos _
  have hc₃ : 0 < exp (10^10) := exp_pos _
  rcases le_total (log ((n:ℝ)/t)) (√(log n*log (log n))) with h|h
  · exact (hsub t ht ht' h).trans (lin K hK (by unfold C; linarith))
  rcases le_total (0.505*log n) (log t) with hx|hx
  · refine (htilt t ht htn hx).trans ?_
    refine (mul_le_mul_of_nonneg_left (hcomp t ht htn hx h) hc₁.le).trans ?_
    refine le_trans ?_ (dom (1000*exp 11000) (by unfold C; linarith))
    nlinarith only [mul_le_mul_of_nonneg_left (hhi hx) (mul_pos hc₁ hp).le]
  rcases le_total (log t + log (log n) - log n/3) (10^8) with hD|hD
  · exact (hsmall t ht hD).trans (lin _ hc₃ (by unfold C; linarith))
  refine (hcross t ht hD (by linarith)).trans ?_
  refine le_trans ?_ (dom (100*exp 20000) (by unfold C; linarith))
  nlinarith only [mul_le_mul_of_nonneg_left (hlo hx hD) (mul_pos hc₂ hp).le]

/-- Both sides, including the minimum of the two logarithmic losses. -/
theorem global_approximation {t : ℕ → ℕ} (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n)
    (hk : Tendsto (fun n : ℕ => (t n:ℝ)/n) atTop (nhds 0)) :
    (fun n => globalScale n (t n)) =O[atTop] (fun n => (f (π n+t n) n:ℝ)) ∧
    (fun n => (f (π n+t n) n:ℝ)) =O[atTop] (fun n => globalScale n (t n) * globalLoss n (t n)) := by
  refine ⟨global_lower ht hk,?_⟩
  obtain ⟨C,hC,h⟩ := global_upper_uniform
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [ht,h,hk.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    eventually_gt_atTop 0] with n hn hf hh hp
  have hn' := (div_lt_iff₀ (Nat.cast_pos.mpr hp : (0:ℝ)<n)).mp hh
  rw [one_div, inv_mul_eq_div] at hn'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (f (π n+t n) n:ℝ))]
  exact (hf _ hn hn'.le).trans ((mul_assoc _ _ _).le.trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le))

end KiwiLean.P16a
