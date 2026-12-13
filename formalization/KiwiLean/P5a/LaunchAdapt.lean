import KiwiLean.P5a.LaunchRows
import KiwiLean.P5a.LaunchScale
import KiwiLean.P5a.RecordContract

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

open KiwiLean.P5a.Replay Real

variable {W B T : ℕ} {δ K D c : ℝ}

theorem ord_bin (hB : 0 < B) (hT : B ≤ T) (hk : k < B) :
    0 ≤ (k:ℝ)/√T ∧ (k:ℝ)/√T + 1/√T ≤ √T := by
  have ht : 0 < T := hB.trans_le hT
  rw [← add_div,div_le_iff₀ (by positivity),← sq,Real.sq_sqrt (Nat.cast_nonneg T)]
  exact ⟨by positivity,by exact_mod_cast (show k+1 ≤ T from hk.trans_le hT)⟩

theorem ord_range (hB : 0 < B) (hT : B ≤ T) (hR : √B ≤ R) (hk : k < B) :
    (k:ℝ)/√T + 1/√T ≤ R := by
  rw [← add_div]
  have hs : (√B:ℝ) ≤ √T := sqrt_le_sqrt (by exact_mod_cast hT)
  refine (div_le_div₀ (by positivity) le_rfl (by positivity) hs).trans ?_
  rw [add_div]
  exact (ord_bin hB le_rfl hk).2.trans hR

theorem adapt_record (ho : OrderedRows N W B R (δ*R) c K)
    (hB : 0 < B) (hT : B ≤ T) (hR : √B ≤ R) (hs : (W:ℝ)*B ≤ D) :
    ∃ row : ∀ w : Fin N → Bool, Row R δ K D N T w,
      c * W * B ≤ ∑ w : Fin N → Bool, ((row w).S.card : ℝ) * (1/2:ℝ)^N := by
  obtain ⟨S,ord,hw,hrow⟩ := ho
  have build (w : Fin N → Bool) : ∃ r : Row R δ K D N T w, r.S = S w := by
    obtain ⟨hsize,he⟩ := hrow w
    have hc : ((S w).card:ℝ) ≤ D := (show ((S w).card:ℝ) ≤ (W:ℝ)*B by
      exact_mod_cast hsize).trans hs
    refine ⟨⟨S w,(fun i => (ord w i:ℝ)/√T),hc,?_,?_,?_⟩,rfl⟩
    · intro k hk
      obtain ⟨h₁,h₂,h₃,_⟩ := he k hk
      exact ⟨h₁,h₂,h₃⟩
    · exact fun k hk => ord_bin hB hT (he k hk).2.2.2.1
    · intro k hk l hl hlt
      obtain ⟨_,_,_,hb,h⟩ := he k hk
      rcases h l hl hlt with ⟨heq,hord⟩|hgap
      · rw [heq,add_assoc,← add_div]
        exact add_le_add le_rfl (div_le_div_of_nonneg_right
          (by exact_mod_cast (show ord w k + 1 ≤ ord w l from hord)) (by positivity))
      · rw [add_assoc]
        exact (add_le_add le_rfl (ord_range hB hT hR hb)).trans
          (hgap.trans (le_add_of_nonneg_right (by positivity)))
  choose row hr using build
  exact ⟨row,by simpa only [hr] using hw⟩

theorem radius_parameters {ε M : ℝ} (hε : 0 < ε) (hM : 2 ≤ M) (he : 2/ε ≤ M)
    (hg : 1 ≤ grain n) (hb : (B:ℝ) ≤ 4 * grain n ^ 2) :
    1 ≤ M * grain n ∧ B ≤ band ε (M * grain n) ∧ √B ≤ M * grain n := by
  have hg' : 0 < grain n := by linarith
  have hr : 2 * grain n ≤ M * grain n := mul_le_mul_of_nonneg_right hM hg'.le
  have hs : 2 * grain n ≤ ε * (M * grain n) := by
    rw [← mul_assoc,mul_comm ε]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp he) hg'.le
  refine ⟨by linarith,Nat.le_floor ?_,Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩⟩
  · rw [← mul_pow]
    nlinarith [pow_le_pow_left₀ (by positivity) hs 2]
  · nlinarith [pow_le_pow_left₀ (by positivity) hr 2]

theorem clock_scale {M : ℝ} (L h : ℕ) (hg : 1 ≤ grain n)
    (hl : (2:ℝ)^h * grain n ≤ √n) :
    (M*grain n)^2 * (((L*(2^h)^2:ℕ):ℝ)+1) ≤ M^2 * (L+1:ℝ) * n := by
  have hg' : 0 < grain n := by linarith
  have h₀ : 1 ≤ ((2:ℝ)^h)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hs
  push_cast
  calc
    _ ≤ (M*grain n)^2 * ((L+1:ℝ)*((2:ℝ)^h)^2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = M^2 * (L+1:ℝ) * ((2:ℝ)^h * grain n)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

/-- The finite geometric contract implies the deterministic input of
the scheme uniformly at all sufficiently large observation horizons. -/
theorem rows_of_records (h : HasRows) : Rows goal := by
  intro ε δ hε _ _
  obtain ⟨L,c,K,_,hc,hK,hs⟩ := h
  obtain ⟨h₀,h₁⟩ := eventually_atTop.mp hs
  let M := max 2 (2/ε)
  have hM : 2 ≤ M := le_max_left _ _
  have hM' : 0 < M := by linarith
  have hp := lossFactor_pos
  refine ⟨fun n => M * grain n,K,c/lossFactor,4,M^2*(L+1:ℝ),
    grain_grows.const_mul_atTop hM',hK.le,by positivity,by positivity,by positivity,?_⟩
  filter_upwards [launch_bracket h₀,grain_grows.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with n hn hg hn'
  obtain ⟨h,hh,hl,hu,ha,hb,hc'⟩ := hn
  obtain ⟨B,hB,hBl,hBu,hB',hml,hmu⟩ :=
    launch_size (by exact_mod_cast hn') hg hl hu ha hb hc'
  obtain ⟨hr,ht,hr'⟩ := radius_parameters hε hM (le_max_right _ _) hg hB'
  have H := h₁ h hh B hB hBl hBu _ (δ*(M*grain n)) hr
  have hm : ((2^h:ℕ):ℝ) * B ≤ 4*goal n := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hmu
  obtain ⟨r,hrow⟩ := adapt_record H (by omega) ht hr' hm
  have hg' : 0 < grain n := by linarith
  refine ⟨by unfold goal; positivity,L*(2^h)^2,clock_scale L h hg hl,r,?_⟩
  refine le_trans ?_ hrow
  push_cast
  exact (mul_le_mul_of_nonneg_left hml (show 0 ≤ c/lossFactor by positivity)).trans_eq
    (by field_simp)

#print axioms rows_of_records

end
end KiwiLean.P5a.Crossing.Dual.Launch