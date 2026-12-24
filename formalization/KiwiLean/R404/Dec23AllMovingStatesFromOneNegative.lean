import KiwiLean.R404.Dec23NegativeAnchorSqueeze
import KiwiLean.R404.Dec23MovingOppositeStates
/-! All nonzero real Stauffer tilts from one negative ordinary integer
anchor. Positive states are not independent copies of negative fields:
the opposite-colour Borel graph and exact finite bias reversal identify
their laws. Includes all moving, not just fixed, parameters. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Real MeasureTheory Metric GPSMarks
open scoped ENNReal Topology
theorem all_nonzero_states_from_one_negative {q:ℕ→Bias}{v:ProbabilityMeasure State}{a:ℝ}(ap:0<a)
    (base:Tendsto (natBiasLaw q) atTop (𝓝 v))
    (raw:Tendsto (fun n:ℕ=>((q n:ℝ)-1/2)*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 (-a)))
    (t:ℝ) (nonzero:t≠0):∃m:ProbabilityMeasure State,MovingState t m:=by
  have negCase (s:ℝ) (sp:0<s):∃m:ProbabilityMeasure State,MovingState (-s) m:=by
    obtain ⟨c,eq⟩:=negative_unit_choose a s ap sp
    refine ⟨v.map (dilate c),?_⟩
    intro R rp big p h
    exact state_at_any_negative_slope ap base raw c rp big p (eq.symm ▸ h)
  rcases nonzero.lt_or_gt with neg|pos
  · simpa only [neg_neg] using negCase (-t) (neg_pos.mpr neg)
  · obtain ⟨m,hm⟩:=negCase t pos
    exact ⟨m.map colourMate,by simpa only [neg_neg] using moving_opposite hm⟩
#print axioms all_nonzero_states_from_one_negative
end KiwiLean.R404.Triangular.GPSPlane