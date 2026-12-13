import KiwiLean.P5e.ConeMeanFloor
import KiwiLean.P5e.ConeUpper

/-! The a.s. cell bound for all ordered subsets implies a strict upper
bound for the K-cell *mean* exponent. Closed-cell endpoint coincidences
are harmless because zero belongs to the cone. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory KiwiLean.P5d KiwiLean.P5e.Squash Visits Finset Filter Real
open scoped Topology Classical
noncomputable section

theorem cells_ordered {d R : ℕ} {K : Set (VectorD d)} (hk : Pointed K) (hR : 0 < R) (w : WalkPath d) :
    ∃ E : Set ↥unitInterval, KiwiLean.P5e.Squash.Ordered K w E ∧
      cells K (R^2) w ≤ (timeCells R (Subtype.val '' E)).card := by
  obtain ⟨s,hs,⟨u,hu,hw⟩,he⟩ := cells_attained K (R^2) w
  refine ⟨u '' (s : Set ℕ),?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact hw _ hi _ hj hij
    · rw [hij,sub_self]; exact hk.zero
    · have h' := cell_order (by positivity) (hu j hj) (hu i hi) hij
      rw [le_antisymm h h',sub_self]; exact hk.zero
  rw [← he]
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨hs hi,(u i:ℝ),⟨u i,⟨i,hi,rfl⟩,rfl⟩,?_,?_⟩
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact (hu i hi).1
  · rw [le_div_iff₀ (by positivity),mul_comm]
    exact (hu i hi).2

section Comparison
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {d R : ℕ} {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}
    {c : ℝ} {K : Set (VectorD d)} (hk₀ : Pointed K) (H : BrownianMesh X μ B)
include hk₀ H

theorem growth_of_half (hR : 1 < R) (hd : ∃ k : ℕ, R = 2^k)
    (hc : c < log (R:ℝ)) (hg : 1/2 ≤ exponent K B) :
    ∃ b > c, ∀ᶠ n : ℕ in atTop, exp (b*n) ≤ cellAvg K ((R^n)^2) B := by
  obtain ⟨k,hk⟩ := hd
  have hp := log_pos (show (1:ℝ) < R by exact_mod_cast hR)
  have he : log (R:ℝ) = k*log 2 := by rw [hk,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have hk' : 0 < k := Nat.pos_of_ne_zero fun hz ↦ by simp [hk,hz] at hR
  obtain ⟨z,hz,hz'⟩ := exists_between (show c/(2*log (R:ℝ)) < 1/2 from
    (div_lt_iff₀ (by positivity)).mpr (by linarith))
  refine ⟨z*(2*log (R:ℝ)),(div_lt_iff₀ (by positivity)).mp hz,?_⟩
  have hh : Tendsto (fun n : ℕ ↦ k*n*2) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ ↦ n)
      (fun n ↦ le_trans (Nat.le_mul_of_pos_left n hk') (by omega)) tendsto_id
  filter_upwards [hh.eventually ((growth hk₀ H).eventually_const_lt (hz'.trans_le hg)),
    eventually_gt_atTop 0] with n hn hn'
  have hm := zero_lt_one.trans_le (avg_one hk₀.closed B (k*n*2))
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have ht : z*((k*n*2:ℕ):ℝ)*log 2 < log (avg K B (k*n*2)) :=
    (lt_div_iff₀ hl).mp ((lt_div_iff₀ (by positivity : 0 < ((k*n*2:ℕ):ℝ))).mp hn)
  have hi : z*(2*log (R:ℝ))*n ≤ log (avg K B (k*n*2)) := by
    rw [he]
    push_cast at ht
    linarith only [ht]
  refine (le_trans (exp_le_exp.mpr hi) (exp_log hm).le).trans_eq ?_
  rw [avg,hk,pow_mul,pow_mul]

theorem lt_half_of_cells (hR : 1 < R) (hd : ∃ k : ℕ, R = 2^k)
    (hc : c < log (R:ℝ))
    (h : ∀ᵐ w ∂(B : Measure (WalkPath d)), ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      (cells K ((R^n)^2) w:ℝ) ≤ A * exp (c*n)) : exponent K B < 1/2 := by
  by_contra! hg
  obtain ⟨b,hb,hb'⟩ := growth_of_half hk₀ H hR hd hc hg
  have hr := Nat.zero_lt_of_lt hR
  refine no_collapse hk₀ H (fun n ↦ (R^n)^2) (fun n ↦ by positivity) ?_
  filter_upwards [h] with w hw
  obtain ⟨A,hK,ht⟩ := hw
  have hh : Tendsto (fun n : ℕ ↦ A*exp (-((b-c)*n))) atTop (𝓝 0) := by
    have hu : Tendsto (fun n : ℕ ↦ (b-c)*n) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hb)
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp hu).const_mul A
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [hb'] with n hn
    exact div_nonneg (Nat.cast_nonneg _) ((exp_pos _).le.trans hn)
  filter_upwards [hb',ht] with n hn hm
  refine (div_le_div₀ (by positivity) hm (exp_pos _) hn).trans_eq ?_
  rw [mul_div_assoc,← exp_sub,show c*(n:ℝ)-b*n = -((b-c)*n) by ring]

end Comparison

theorem exponent_lt_half {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {K : Set (VectorD d)} (hd : 2 ≤ d) (hs : S.PosDef) (hk : Pointed K)
    (hi : (interior K).Nonempty) : exponent K (wiener S) < 1/2 := by
  obtain ⟨R,hR,hr,c,hc,hw⟩ := cone_cells hd hs hk hi
  refine lt_half_of_cells hk (wiener_spec S) hR hr hc ?_
  filter_upwards [hw] with w he
  obtain ⟨C,hC,ht⟩ := he
  refine ⟨C,hC,?_⟩
  filter_upwards [ht] with n hn
  obtain ⟨E,hm,hu⟩ := cells_ordered hk (show 0 < R^n by positivity) w
  exact le_trans (Nat.cast_le.mpr hu) (hn E hm)

#print axioms exponent_lt_half
end
end KiwiLean.P5e.KOrder