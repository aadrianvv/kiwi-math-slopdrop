module

public import KiwiLean.P5a.DyadicLadder
public import KiwiLean.P5a.MovingJoint
public import KiwiLean.P5a.MovingRefinement
public import KiwiLean.P5a.SparseRadius

/-! # Normalized variance at one step of the clipped ladder -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real Finset MeasureTheory ClockGrid

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    {d n m : ℕ} {r : ℤ} {ρ B c : ℝ} {S : ℕ → ℝ} {z : ℕ → ℤ}

noncomputable def refineConstant (A c B : ℝ) :=
  A * (432*(32+24*B) + 18432*c)

theorem refineConstant_nonneg {A : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) (hB : 0 ≤ B) :
    0 ≤ refineConstant A c B := by unfold refineConstant; positivity

private theorem refine_arithmetic {A u w w' H N Q : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hB : 0 ≤ B) (hw : 0 ≤ w) (hH : 0 ≤ H) (hu : 0 ≤ u) (hQ : 0 ≤ Q)
    (hk : N*w = H) (hw' : 2*w' = w) :
    let V := 32*(c*u)*H + (32+24*B)*H*Q
    4 * (3 * ((24*A*w'*V + 24*A*w*V) + N*(3*(8*A*w*(16*(c*u)*w))))) ≤
      w*H*(refineConstant A c B * (Q+u)) := by
  intro V
  have he : w' = w/2 := by linarith
  have h₁ := congrArg (fun t : ℝ => A*c*u*w*t) hk
  have h₂ : 0 ≤ A*w*H*(32+24*B)*u := by positivity
  have h₃ : 0 ≤ A*w*H*c*Q := by positivity
  unfold V refineConstant
  rw [he]
  linarith only [h₁,h₂,h₃]

theorem refinement_frozen [IsProbabilityMeasure μ] (hY : MemLp Y 2 μ)
    (hμ : ∫ ω, Y ω ∂μ = 0) (hpos : ∀ x : ℝ, |x| ≤ 2 → 1 ≤ clock μ Y x)
    (hc : 1 ≤ c) (hC : ∀ x, clock μ Y x ≤ c/2)
    (hρ : 1 ≤ ρ) (hB : 0 ≤ B)
    (h : VarianceInputs μ Y S n r d ρ B)
    (hm : start (log n) ≤ m+1) (hd : m+1 < d)
    (hz : IsSchedule r (2^d) z) (j : ℕ) :
    let D := density (clock μ Y) S z n r d
    let a := weights ρ D (univ : Finset (ClockNode (m+1)))
    let F := refineConstant (1 + ∫ x, Y x ^ 2 ∂μ) c B
    let K := ρ^(1/3:ℝ)
    let T := fun i => comparisonIncrement μ Y S z n r d (c*precision (ρ^(2/3:ℝ)) i) (m := m+1)
    frozenVariance μ Y n (fun t y => ∑ p, a p * (T (j+1) p t y - T j p t y)) ≤
      width d (m+1) * (2:ℝ)^d * (F * (√ρ * log (2*ρ)^4 + K^2*(1/2:ℝ)^j + 1)) := by
  intro D a F K T
  have hK := clock_nonneg (hY.integrable (by norm_num)) hμ
  have hr := zero_lt_one.trans_le hρ
  let R := ρ^(2/3:ℝ)
  let u := precision R j
  let v := precision R (j+1)
  have hR : 0 ≤ R := rpow_nonneg hr.le _
  have hv : 1 ≤ v := precision_ge_one _ _
  have hu : 1 ≤ u := precision_ge_one _ _
  have hvu : v ≤ u := precision_antitone hR (Nat.le_succ _)
  have hc' := le_mul_of_one_le_right (zero_le_one.trans hc) hv
  have hh := h m hm hd
  have hy : 0 ≤ ∫ x, Y x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hA := add_nonneg zero_le_one hy
  have ha : ∀ p ∈ univ, |a p| ≤ 2 := weights_bound hr (density_nonneg hK)
  refine (hh.1.weighted_refinement hh.2.1 hY hμ hpos ((zero_lt_one.trans_le hc).trans_le hc')
    (fun x => (hC x).trans (div_le_div_of_nonneg_right hc' (by norm_num)))
    (mul_le_mul_of_nonneg_left hvu (zero_le_one.trans hc)) hz.1 hd univ a ha).trans ?_
  have hw : (2:ℝ) * width d (m+2) = width d (m+1) := by exact_mod_cast (width_split hd).symm
  have hk : (2:ℝ)^(m+1) * width d (m+1) = (2:ℝ)^d := by exact_mod_cast width_mul hd.le
  refine (refine_arithmetic hA (zero_le_one.trans hc) hB (Nat.cast_nonneg _)
    (by positivity : 0 ≤ (2:ℝ)^d) (zero_le_one.trans hu)
    (by positivity : 0 ≤ √ρ * log (2*ρ)^4) hk hw).trans ?_
  have hF : 0 ≤ F := refineConstant_nonneg hA (zero_le_one.trans hc) hB
  have he : K^2 = R := by unfold K R; rw [← rpow_mul_natCast hr.le]; norm_num
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hF
  rw [he]
  have hu' : u ≤ 1 + R * (1/2:ℝ)^j := precision_step hR j
  linarith only [hu']

end KiwiLean.P5a.SparseReplay
