module

public import KiwiLean.P16a.Uniform
public import KiwiLean.P16a.Lower
public import KiwiLean.P16a.Moderate

/-! Reduction from arbitrary sublinear family sizes to the dense end.
Replace the excess at indices where the requested estimate already holds
by π(n). The uniform estimate forces the modified excess to have exponent 1. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Real Asymptotics Topology
open scoped Nat.Prime
noncomputable section

def logScale (n t : ℕ) : ℝ :=
  max (log n * B (log t / log n)) (log (log ((n:ℝ)/t) + log (log n)))

variable {t : ℕ → ℕ} {ε : ℝ}

theorem logScale_pos :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ≤ n → 0 < logScale n t := by
  filter_upwards [(tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually (eventually_gt_atTop 1)]
    with n hn t ht htn
  change 1 < log (log n) at hn
  have hu := log_nonneg ((one_le_div (by positivity : (0:ℝ) < t)).mpr (Nat.cast_le.mpr htn))
  exact lt_of_lt_of_le (log_pos (by linarith : 1 < log ((n:ℝ)/t) + log (log n)))
    (le_max_right _ _)

private lemma sparse (hε : 0 < ε) {x : ℝ} (hx : x < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → π n + t < n → log t / log n ≤ x →
      |log (f (π n+t) n) - logScale n t| ≤ ε * logScale n t := by
  have hlim := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hr := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlim
  have hB := B_pos hx
  filter_upwards [uniform_log,hlim.eventually_ge_atTop 2,
    hr.eventually (gt_mem_nhds (by positivity : 0 < B x/2)),
    hr.eventually (gt_mem_nhds (by positivity : 0 < ε*B x/200000))]
    with n hun hn h₁ h₂ t ht hk hθ
  let L := log n
  let J := log L
  let U := log ((n:ℝ)/t)
  change 2 ≤ L at hn
  change J/L < B x/2 at h₁
  change J/L < ε*B x/200000 at h₂
  have hl : 0 < L := by linarith
  have hj : 0 < J := log_pos (by linarith : 1 < L)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have ht' : 0 < (t:ℝ) := by positivity
  have hu : 0 ≤ U := log_nonneg ((one_le_div ht').mpr (Nat.cast_le.mpr (by omega)))
  have hul : U ≤ L := by
    unfold U L
    rw [log_div hn'.ne' ht'.ne']
    exact sub_le_self _ (log_natCast_nonneg t)
  have hb := mul_le_mul_of_nonneg_left (antitone_B hθ) hl.le
  have hscale : log (U+J) ≤ L*B (log t/log n) := by
    have hu₂ : U+J ≤ L*L := by
      unfold J
      nlinarith [log_le_sub_one_of_pos hl]
    refine (log_le_log (by positivity) hu₂).trans ?_
    rw [log_mul hl.ne' hl.ne']
    change J+J ≤ _
    linarith only [hb,(div_lt_iff₀ hl).mp h₁]
  unfold logScale
  rw [max_eq_left hscale]
  refine (hun t ht hk).trans ?_
  change 200000*J ≤ ε*(L*B (log t/log n))
  linarith only [(div_lt_iff₀ hl).mp h₂,mul_le_mul_of_nonneg_left hb hε.le]

private lemma pi_growth : Growth Nat.primeCounting 1 := by
  apply Growth.of_power_bounds zero_le_one
  · filter_upwards [eventually_rpow_le_primeCounting (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (1:ℝ)/2 < 1),eventually_gt_atTop 0] with n hh hn
    rw [rpow_one,Nat.floor_natCast] at hh
    exact Nat.cast_pos.mp ((rpow_pos_of_pos (by positivity : 0 < (n:ℝ)) _).trans_le hh)
  · intro x hx hx'
    filter_upwards [eventually_mul_rpow_le_primeCounting hx hx' (by norm_num : (0:ℝ) < 2),
      eventually_gt_atTop 0] with n hh hn
    rw [rpow_one,Nat.floor_natCast] at hh
    apply Nat.floor_lt (by positivity) |>.mpr
    linarith only [hh,rpow_pos_of_pos (Nat.cast_pos.mpr hn : (0:ℝ)<n) x]
  intro x hx
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hh : π n ≤ n := by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_zero]
    simpa only [Nat.card_Ioc, Nat.sub_zero] using Finset.card_filter_le (Finset.Ioc 0 n) Nat.Prime
  refine hh.trans (Nat.le_floor ?_)
  exact (rpow_one _).symm.trans_le
    (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) hx.le)

private theorem growth_deficit {s : ℕ → ℕ} (h : Growth s 1) :
    (fun n : ℕ => log ((n:ℝ) / s n)) =o[atTop] (fun n => log n) := by
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact fun hh => ((log_pos (Nat.one_lt_cast.mpr hn : (1:ℝ) < n)).ne' hh).elim
  have hr := (tendsto_const_nhds (x := (1:ℝ))).sub h.rate
  rw [sub_self] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop 1,h.pos] with n hn hs
  rw [log_div (by positivity) (by positivity),sub_div,div_self (log_pos
    (Nat.one_lt_cast.mpr hn : (1:ℝ)<n)).ne']

def LogClose (ε : ℝ) (n t : ℕ) : Prop :=
  |log (f (π n+t) n) - logScale n t| ≤ ε * logScale n t

theorem close_of_dense (ht : ∀ᶠ n in atTop, 1 ≤ t n ∧ π n+t n<n)
    (hk : Tendsto (fun n => ((π n+t n:ℕ):ℝ)/n) atTop (𝓝 0)) (hε : 0 < ε)
    (hd : ∀ s : ℕ → ℕ, (∀ᶠ n in atTop, 1 ≤ s n ∧ π n+s n<n) →
      Tendsto (fun n => ((π n+s n:ℕ):ℝ)/n) atTop (𝓝 0) →
      (fun n : ℕ => log ((n:ℝ) / s n)) =o[atTop] (fun n => log n) →
      ∀ᶠ n in atTop, LogClose ε n (s n)) :
    ∀ᶠ n in atTop, LogClose ε n (t n) := by
  classical
  let s (n : ℕ) := if LogClose ε n (t n) then π n else t n
  have hs : ∀ᶠ n in atTop, 0 < s n := by
    filter_upwards [ht,pi_growth.pos] with n hn hp
    unfold s
    split <;> omega
  have hs' : Tendsto (fun n => ((π n+s n:ℕ):ℝ)/n) atTop (𝓝 0) := by
    have hu := hk.const_mul (2:ℝ)
    rw [mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun n => ?_)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show π n+s n ≤ 2*(π n+t n) by unfold s; split <;> omega)
  have hs₀ : ∀ᶠ n in atTop, 1 ≤ s n ∧ π n+s n<n := by
    filter_upwards [hs,hs'.eventually (gt_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with n hn h₁ hn₀
    exact ⟨hn,Nat.cast_lt.mp ((div_lt_one (Nat.cast_pos.mpr hn₀ : (0:ℝ)<n)).mp h₁)⟩
  have hg : Growth s 1 := by
    refine ⟨hs,tendsto_order.mpr ⟨?_,?_⟩⟩
    · intro x hx
      filter_upwards [ht,pi_growth.rate.eventually_const_lt hx,sparse hε hx] with n hn hp hu
      unfold s
      split
      · exact hp
      · rename_i h
        exact lt_of_not_ge (fun hx => h (hu (t n) hn.1 hn.2 hx))
    · intro x hx
      filter_upwards [hs₀,Growth.id.rate.eventually_lt_const hx] with n hn hh
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right
        (log_le_log (by exact_mod_cast hn.1 : (0:ℝ)<s n)
          (Nat.cast_le.mpr (by omega : s n ≤ n))) (log_natCast_nonneg n)) hh
  filter_upwards [hd s hs₀ hs' (growth_deficit hg)] with n hn
  by_contra h
  exact h (by simpa only [s,ite_eq_right h] using hn)

theorem equivalent_of_close (ht : ∀ᶠ n in atTop, 1 ≤ t n ∧ π n+t n<n)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, LogClose ε n (t n)) :
    (fun n => log (f (π n+t n) n)) ~[atTop] (fun n => logScale n (t n)) := by
  apply isEquivalent_of_tendsto_one
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht,hu (ε/2) (half_pos hε),logScale_pos] with n hn h hp
  have hpos := hp _ hn.1 (by omega : t n ≤ n)
  rw [Pi.div_apply,Real.dist_eq,div_sub_one hpos.ne',abs_div,abs_of_pos hpos,div_lt_iff₀ hpos]
  exact lt_of_le_of_lt h (mul_lt_mul_of_pos_right (half_lt_self hε) hpos)

end
end KiwiLean.P16a
