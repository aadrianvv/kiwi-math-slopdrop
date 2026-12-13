import KiwiLean.P5a.RecordScale
import KiwiLean.P5a.RecordForest

/-! A constant fraction survives all eligibility tests. -/
namespace KiwiLean.P5a.Replay
open Filter Real
noncomputable section

private theorem keep_fraction {b m B r c q P V E : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hB : 0 < B) (hc : 0 < c) (hq : 0 < q) (hq' : 8 ≤ c*q) (hb' : b*q ≤ B)
    (hr : r*q ≤ m) (hquota : B ≤ 2*q*b) (hp : c*m*B ≤ P) (he : E ≤ c/4)
    (h : b*P ≤ m*(b*b) + r*(b*B) + 8*B*V + b*B*m*E) :
    c/(32*q)*m*B ≤ V := by
  have hh : 8*b ≤ c*B := by
    linarith only [mul_le_mul_of_nonneg_right hq' hb,mul_le_mul_of_nonneg_left hb' hc.le]
  have hr' : 8*r ≤ c*m := by
    apply le_of_mul_le_mul_right _ hq
    linarith only [mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ 8 by norm_num),
      mul_le_mul_of_nonneg_left hq' hm]
  have hf : c*m*b ≤ 16*V := by
    apply le_of_mul_le_mul_right _ hB
    linarith only [h,mul_le_mul_of_nonneg_left hp hb,
      mul_le_mul_of_nonneg_right hh (show 0 ≤ m*b by positivity),
      mul_le_mul_of_nonneg_right hr' (show 0 ≤ b*B by positivity),
      mul_le_mul_of_nonneg_left he (show 0 ≤ b*B*m by positivity)]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hquota (show 0 ≤ c*m by positivity),
    mul_le_mul_of_nonneg_right hf hq.le]

theorem certified_growth :
    ∃ (L : ℕ) (c A : ℝ), 0 < L ∧ 0 < c ∧ 0 ≤ A ∧ ∀ᶠ h : ℕ in atTop,
      ∀ B : ℕ, 2 ≤ B → 2 * mass h ≤ B → (B:ℝ) ≤ 4 * mass h →
      ∃ b ≤ B, c * (2:ℝ)^h * B ≤
        av (L*(2^h)^2) (fun w ↦ (value b (4*h) (2^h) A w : ℝ)) := by
  obtain ⟨L,c,hL,hc,hgrow⟩ := finite_growth
  obtain ⟨q,hq⟩ := exists_nat_gt (8/c)
  have hq' : 0 < (q:ℝ) := lt_trans (by positivity) hq
  have hq₀ := Nat.cast_pos.mp hq'
  have hcq : 8 ≤ c*(q:ℝ) := by linarith only [(div_lt_iff₀ hc).mp hq]
  let δ := (1/10:ℝ)^(2*q)
  have hd : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let A := log (64/δ)
  have ha : 0 ≤ A := log_nonneg ((one_le_div hd).mpr (by linarith))
  refine ⟨L,c/(32*q),A,hL,by positivity,ha,?_⟩
  filter_upwards [hgrow,quota_large hq₀ hd,rare_both L hq₀ (show 0 < c/4 by positivity),
    eventually_ge_atTop (1:ℕ)] with h hp hbig he hh
  intro B hB hm hM
  obtain ⟨hb,hf,hl⟩ := hbig B hm
  let b := B/q
  let m := (2:ℕ)^h
  let n := L*m^2
  have hB' : 0 < (B:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm' : (m:ℝ) = (2:ℝ)^h := by simp [m]
  have hh' := replay_average (B := B) (m := m) (n := n) (F := pack B m)
    hb hd.le hu (loss_small hd hh hb hl) (m/q) (fun w _ ↦ attain_pack B m w)
  refine ⟨b,Nat.div_le_self _ _,?_⟩
  rw [← hm']
  apply keep_fraction (b := (b:ℝ)) (r := ((m/q:ℕ):ℝ)) (P := packed m B n)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hB' hc hq' hcq _ _ _ _ he hh'
  · exact_mod_cast Nat.div_mul_le_self B q
  · exact_mod_cast Nat.div_mul_le_self m q
  · exact_mod_cast hf
  · rw [hm']
    exact hp B hB hm hM

#print axioms certified_growth
end
end KiwiLean.P5a.Replay
