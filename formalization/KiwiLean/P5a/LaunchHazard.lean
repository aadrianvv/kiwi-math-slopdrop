import KiwiLean.P5a.LaunchOccupancy

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

open scoped Classical

variable {u : ℕ} {d : Bool} {b y τ : ℝ}

/-- Distances paid by a possible straddle, clipped at the full
crossing width. The one-unit padding avoids all small-strip issues. -/
def cap (R a : ℝ) : ℝ := min (1+a) (2*R)

def hazard (R y : ℝ) (d : Bool) (s : State) :=
  y / (side d (sk R s) + y)

def fee (π : Measure Proposal) (E : Set Tape) (R b y : ℝ) (N u i : ℕ) (d : Bool) :=
  ∫ ω, (draws E R b N u i d).indicator
    (fun x => hazard R y d (path R N i x)) ω ∂source π

def bill (π : Measure Proposal) (E : Set Tape) (R b y : ℝ) (N u j H : ℕ) (d : Bool) :=
  ∑ q ∈ Finset.range H, fee π E R b y N u (j+q) d

theorem cap_one (hr : 1 ≤ R) {a : ℝ} (ha : 0 < a) : 1 ≤ cap R a :=
  le_min (by linarith) (by linarith)

theorem hazard_bounds (hr : 0 < R) (hy : 0 < y) (d : Bool) (s : State) :
    0 ≤ hazard R y d s ∧ hazard R y d s ≤ 1 := by
  have hx := side_pos d (sk_live s hr)
  exact ⟨div_nonneg hy.le (add_pos hx hy).le,
    (div_le_one (add_pos hx hy)).mpr (le_add_of_nonneg_left hx.le)⟩

theorem hazard_meas (R y : ℝ) (d : Bool) : Measurable (hazard R y d) :=
  measurable_const.div (((side_meas d).comp (sk_meas R)).add_const y)

theorem hazard_int (π : Measure Proposal) [IsProbabilityMeasure π] (hr : 0 < R)
    (hy : 0 < y) (N i : ℕ) (d : Bool) :
    Integrable (fun x => hazard R y d (path R N i x)) (source π) :=
  (integrable_const (1:ℝ)).mono'
    ((hazard_meas R y d).comp (path_meas R N i)).aestronglyMeasurable
    (ae_of_all _ fun x => by
      obtain ⟨hl,hu⟩ := hazard_bounds hr hy d (path R N i x)
      rw [Real.norm_of_nonneg hl]
      exact hu)

theorem fee_le (π : Measure Proposal) [IsProbabilityMeasure π]
    (hr : 0 < R) (hy : 0 < y) (h : MeasurableSet E) (b : ℝ) (N u i : ℕ) (d : Bool) :
    fee π E R b y N u i d ≤ (source π).real (draws E R b N u i d) := by
  simpa only [fee,one_mul] using (gated_integral (draws_meas h R b N u i d)
    (hazard_int π hr hy N i d) (fun x _ => hazard_bounds hr hy d (path R N i x))).2

theorem fee_split (π : Measure Proposal) [IsProbabilityMeasure π]
    (hr : 0 < R) (hy : 0 < y) (h : MeasurableSet E) (hb : 0 < b) (N u i : ℕ) (d : Bool) :
    fee π E R b y N u i d ≤ fee π E R (b/2) y N u i d +
      (2*y/b) * (source π).real (draws E R b N u i d) := by
  have hd := draws_meas h R b N u i d
  have he := draws_meas h R (b/2) N u i d
  have hi := hazard_int π hr hy N i d
  have hc := (integrable_const (μ := source π) (2*y/b)).indicator hd
  refine (integral_mono (hi.indicator hd) ((hi.indicator he).add hc) ?_).trans_eq ?_
  · intro ω
    rw [Pi.add_apply]
    by_cases hw : ω ∈ draws E R b N u i d
    · rw [indicator_of_mem hw,indicator_of_mem hw]
      by_cases hw' : ω ∈ draws E R (b/2) N u i d
      · rw [indicator_of_mem hw']
        exact le_add_of_nonneg_right (by positivity)
      rw [indicator_of_notMem hw',zero_add]
      have hx : b/2 < side d (sk R (path R N i ω)) := lt_of_not_ge
        (fun hh => hw' ⟨hw.1,hw.2.1,hw.2.2.1,hh⟩)
      exact (div_le_div_iff₀ (add_pos (side_pos d (sk_live _ hr)) hy) hb).mpr
        (by nlinarith [mul_lt_mul_of_pos_left hx hy])
    · rw [indicator_of_notMem hw,indicator_of_notMem hw,add_zero]
      exact indicator_nonneg (fun _ _ => (hazard_bounds hr hy d _).1) _
  · simp only [Pi.add_apply]
    rw [integral_add (hi.indicator he) hc,integral_indicator_const _ hd,smul_eq_mul,mul_comm _ (2*y/b)]
    rfl

theorem bill_split (π : Measure Proposal) [IsProbabilityMeasure π]
    (hr : 0 < R) (hy : 0 < y) (h : MeasurableSet E) (hb : 0 < b)
    (N u j H : ℕ) (d : Bool) :
    bill π E R b y N u j H d ≤ bill π E R (b/2) y N u j H d +
      (2*y/b) * ∑ q ∈ Finset.range H, (source π).real (draws E R b N u (j+q) d) := by
  rw [bill,bill,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => fee_split π hr hy h hb N u _ d

/-- Each outer shell has cost O(s y); geometric summation is done by
induction on a dyadic cover, so no sum over fractional scales is needed. -/
theorem bill_bound (hr : 0 < R) (hp : ∀ᵐ p ∂π, live p)
    (hτ : 0 < τ) (hπ : 0 < π.real (wide τ)) (hE : Early j E)
    (hc : ∀ ω ∈ E, remain (path R N j ω) ≤ u+1)
    (d : Bool) (H : ℕ) (hy : 1 ≤ y) (hb : 1 ≤ b) :
    bill π E R b y N u j H d ≤
      4 * (stripCost π τ * (source π).real E) * b * y := by
  have hy' : 0 < y := by linarith
  have hn := mul_nonneg (stripCost_pos hτ hπ).le
    (show 0 ≤ (source π).real E from measureReal_nonneg)
  have crud {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 2) :
      bill π E R s y N u j H d ≤ 4 * (stripCost π τ * (source π).real E) * s * y := by
    refine (Finset.sum_le_sum fun q _ => fee_le π hr hy' hE.1 s N u (j+q) d).trans
      ((occupancy hr hp hτ hπ hE hc d H hs).trans ?_)
    have hz : s^2 ≤ 4*s*y := by nlinarith
    exact (mul_le_mul_of_nonneg_left hz hn).trans_eq (by ring)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ) < 2)
  induction m generalizing b with
  | zero =>
    rw [pow_zero] at hm
    exact (hm.not_ge hb).elim
  | succ m ih =>
    rcases le_or_gt b 2 with hs|hs
    · exact crud hb hs
    have hb' : 0 < b := by linarith
    have hu := bill_split π hr hy' hE.1 hb' N u j H d
    have hh := ih (b := b/2) (by linarith) (by rw [pow_succ] at hm; linarith)
    refine hu.trans ((add_le_add hh (mul_le_mul_of_nonneg_left
      (occupancy hr hp hτ hπ hE hc d H hb) (by positivity))).trans_eq ?_)
    field_simp
    ring

end
end KiwiLean.P5a.Crossing.Dual.Launch