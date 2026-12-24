import KiwiLean.R398.DiameterLimit

/-! A logarithmically growing angular net. All eventual estimates are
uniform in the grid thresholds, with no error term hidden in the choice
of mesh. The finite term (2J)^(2n) is dominated by a small power of r. -/

namespace KiwiLean.R398

open Filter Real
open scoped Topology
noncomputable section

def logLoss (r : ℝ) : ℝ := (log (log r)/log r)^2

def exponentBudget (η : ℝ) : ℝ := 6 + 2*(oneArmExponent+η)
def meshStep (η : ℝ) : ℝ := min 1 (η/(4*exponentBudget η))
def meshSize (η r : ℝ) : ℝ := meshStep η * log r / log (log r)
def angularMesh (η r : ℝ) : ℕ := ⌊meshSize η r⌋₊

theorem exponentBudget_pos {η : ℝ} (hη : 0 < η) : 0 < exponentBudget η := by
  unfold exponentBudget
  have := oneArmExponent_pos
  positivity

theorem meshStep_pos {η : ℝ} (hη : 0 < η) : 0 < meshStep η :=
  lt_min zero_lt_one (div_pos hη (mul_pos (by norm_num) (exponentBudget_pos hη)))

theorem meshStep_le_one (η : ℝ) : meshStep η ≤ 1 := min_le_left _ _

theorem meshStep_budget {η : ℝ} (hη : 0 < η) :
    exponentBudget η * meshStep η ≤ η/4 := by
  have he := exponentBudget_pos hη
  calc
    _ ≤ exponentBudget η * (η/(4*exponentBudget η)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) he.le
    _ = _ := by field_simp

theorem eventually_log_le_rpow {s : ℝ} (hs : 0 < s) :
    ∀ᶠ r : ℝ in atTop, log r ≤ r^s := by
  filter_upwards [(isLittleO_log_rpow_atTop hs).bound (show (0:ℝ) < 1 by norm_num),
    eventually_ge_atTop (0:ℝ)] with r h hr
  rw [one_mul]
    at h
  simp only [Real.norm_eq_abs] at h
  rw [abs_of_nonneg (Real.rpow_nonneg hr s)] at h
  exact (le_abs_self _).trans h

theorem meshSize_atTop {η : ℝ} (hη : 0 < η) : Tendsto (meshSize η) atTop atTop := by
  let δ := meshStep η
  have hδ := meshStep_pos hη
  have hlim : Tendsto (fun r : ℝ => δ*(log r)^((1:ℝ)/2)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_log_atTop).const_mul_atTop hδ
  apply tendsto_atTop_mono' _ _ hlim
  filter_upwards [tendsto_log_atTop.eventually (eventually_log_le_rpow (by norm_num : (0:ℝ)<1/2)),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_gt_atTop (0:ℝ)),
    tendsto_log_atTop.eventually (eventually_gt_atTop (0:ℝ))] with r hK hk hL
  change δ*(log r)^((1:ℝ)/2) ≤ δ*log r/log (log r)
  apply (le_div_iff₀ hk).2
  calc
    _ ≤ (δ*(log r)^((1:ℝ)/2))*(log r)^((1:ℝ)/2) :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    _ = δ*log r := by
      rw [mul_assoc,← Real.rpow_add hL]
      norm_num

theorem eventually_mesh {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r : ℝ in atTop, 1 ≤ r ∧ 0 < log r ∧ 1 ≤ log (log r) ∧
      2 ≤ angularMesh η r ∧ (angularMesh η r:ℝ) ≤ log r ∧
      meshSize η r ≤ 2*(angularMesh η r:ℝ) ∧
      (angularMesh η r:ℝ)*log (log r) ≤ meshStep η*log r := by
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually (eventually_gt_atTop (0:ℝ)),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (1:ℝ)),
    (meshSize_atTop hη).eventually (eventually_ge_atTop (4:ℝ))] with r hr hL hK hx
  change 1 ≤ log (log r) at hK
  have hk : 0 < log (log r) := zero_lt_one.trans_le hK
  have hfloor : meshSize η r < (angularMesh η r:ℝ)+1 := Nat.lt_floor_add_one _
  have hfloor' : (angularMesh η r:ℝ) ≤ meshSize η r := Nat.floor_le (by linarith)
  refine ⟨hr,hL,hK,by exact_mod_cast (show (2:ℝ) ≤ (angularMesh η r:ℝ) by linarith),
    hfloor'.trans ?_,by linarith,?_⟩
  · have hm := meshStep_le_one η
    have h₁ := mul_le_mul_of_nonneg_right hm hL.le
    have h₂ := mul_le_mul_of_nonneg_left hK hL.le
    exact (div_le_iff₀ hk).2 (by linarith)
  · exact (le_div_iff₀ hk).1 hfloor'

def amplification (n : ℕ) (η : ℝ) : ℝ :=
  (2*(n:ℝ)^2)^(2*n) * ((n:ℝ)^2)^(oneArmExponent+η)

theorem eventually_amplification {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r : ℝ in atTop, amplification (angularMesh η r) η ≤ r^(η/4) := by
  filter_upwards [eventually_mesh hη] with r hmesh
  obtain ⟨hr,hL,hK,hn,hnL,_,hmesh'⟩ := hmesh
  let n := angularMesh η r
  let K := log (log r)
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl := Real.log_le_log (by linarith : 0 < (n:ℝ)) hnL
  have hlog2 : log 2 ≤ K := (by have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2); norm_num at h ⊢; exact h
    : log 2 ≤ 1).trans hK
  have h₁ : log (2*(n:ℝ)^2) ≤ 3*K := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    dsimp [K] at *
    linarith
  have h₂ : log ((n:ℝ)^2) ≤ 2*(n:ℝ)*K := by
    rw [Real.log_pow]
    have hnK := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by linarith) (show 0 ≤ K by linarith)
    dsimp [K] at *
    linarith
  have hex : 0 ≤ oneArmExponent+η := by linarith [oneArmExponent_pos]
  have hlog : log (amplification n η) ≤ (η/4)*log r := by
    unfold amplification
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_rpow (by positivity)]
    push_cast
    calc
      _ ≤ (2*(n:ℝ))*(3*K)+(oneArmExponent+η)*(2*(n:ℝ)*K) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) (mul_le_mul_of_nonneg_left h₂ hex)
      _ = exponentBudget η*((n:ℝ)*K) := by unfold exponentBudget; ring
      _ ≤ exponentBudget η * (meshStep η * log r) :=
        mul_le_mul_of_nonneg_left hmesh' (exponentBudget_pos hη).le
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (meshStep_budget hη) hL.le
  change amplification n η ≤ r^(η/4)
  apply (Real.log_le_iff_le_exp (by unfold amplification; positivity)).mp at hlog
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hr),mul_comm]
  exact hlog

theorem eventually_mesh_resolution {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r : ℝ in atTop, 1/(angularMesh η r:ℝ)^2 ≤ (4/(meshStep η)^2)*logLoss r := by
  filter_upwards [eventually_mesh hη] with r hmesh
  obtain ⟨_,hL,hK,hn,_,hm,_⟩ := hmesh
  let n := angularMesh η r
  let δ := meshStep η
  have hn' : 0 < (n:ℝ) := by positivity
  have hδ := meshStep_pos hη
  have hk : 0 < log (log r) := zero_lt_one.trans_le hK
  have hlow := (div_le_iff₀ hk).1 hm
  have hd : 1/(n:ℝ) ≤ (2/δ)*(log (log r)/log r) := by
    rw [div_mul_div_comm]
    apply (div_le_div_iff₀ hn' (mul_pos hδ hL)).2
    simpa only [one_mul,mul_assoc,mul_comm (log (log r))] using hlow
  have hh := pow_le_pow_left₀ (by positivity) hd 2
  simpa only [div_pow,mul_pow,one_pow,show (2:ℝ)^2 = 4 by norm_num,logLoss] using hh

theorem eventually_grid_ready {η R : ℝ} (hη : 0 < η) (hR : 0 ≤ R) :
    ∀ᶠ r : ℝ in atTop,
      (↑((angularMesh η r)^2):ℝ)*R*bump (angularMesh η r) ≤ r := by
  have hs : Tendsto (fun r : ℝ => r^((1:ℝ)/2)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_mesh hη,eventually_log_le_rpow (by norm_num : (0:ℝ)<1/4),
    hs.eventually (eventually_ge_atTop (3*R))] with r hmesh hl hrR
  obtain ⟨hr,_,_,hn,hnL,_,_⟩ := hmesh
  let n := angularMesh η r
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hh₁ : (r^((1:ℝ)/4))^2 = r^((1:ℝ)/2) := by rw [← Real.rpow_mul_natCast hp.le]; norm_num
  have hh₂ : r^((1:ℝ)/2)*r^((1:ℝ)/2)=r := by rw [← Real.rpow_add hp]; norm_num
  push_cast
  change (n:ℝ)^2*R*bump n ≤ r
  calc
    _ ≤ (n:ℝ)^2*R*3 := mul_le_mul_of_nonneg_left (bump_le_three hn) (by positivity)
    _ ≤ (r^((1:ℝ)/4))^2*R*3 := by
      have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ n by positivity) (hnL.trans hl) 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hR) (by norm_num)
    _ = r^((1:ℝ)/2)*(3*R) := by rw [hh₁]; ring
    _ ≤ r^((1:ℝ)/2)*r^((1:ℝ)/2) := mul_le_mul_of_nonneg_left hrR (by positivity)
    _ = r := hh₂

theorem eventually_power_le_logLoss {s : ℝ} (hs : 0 < s) :
    ∀ᶠ r : ℝ in atTop, r^(-s) ≤ logLoss r := by
  have hhalf : 0 < s/2 := by positivity
  filter_upwards [eventually_log_le_rpow hhalf,eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually (eventually_gt_atTop (0:ℝ)),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (1:ℝ))]
    with r hl hr hL hK
  have h₁ := pow_le_pow_left₀ hL.le hl 2
  rw [← Real.rpow_mul_natCast hr.le, show s/2*(↑(2:ℕ):ℝ) = s by norm_num] at h₁
  rw [Real.rpow_neg hr.le, ← one_div]
  unfold logLoss
  rw [div_pow]
  change 1 ≤ log (log r) at hK
  exact (one_div_le_one_div_of_le (by positivity) h₁).trans
    (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (log (log r)-1)]) (by positivity))

end
end KiwiLean.R398
