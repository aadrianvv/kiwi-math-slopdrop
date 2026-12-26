import KiwiLean.S0009.FairLaw
import KiwiLean.S0009.TraceEstimate
import KiwiLean.S0009.Contest

/-! Smoothing the remaining hitting time. One unused crossing
provides the time density while the independent maxima comparison
provides the spatial price. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt
variable (V : Tilt)

lemma stopped_upper {a b n : ℕ} {u : ℝ} (s : V.Smooth b u) {W : Set Word}
    (d : W ⊆ duration n)
    (test : ∀ v ∈ pass a, ∀ w ∈ pass b, ∀ t : Word, v++w++t ∈ W → (v,t) ∈ V.Contest) :
    (V.stopped (a+b)).real (appendEvent W) ≤ u*((V.through a).prod V.experiment).real V.Contest := by
  rw [stopped,←one_mul (((V.through (a+b)).prod V.experiment).real _)]
  apply slice_right zero_le_one (V.smooth_nn s)
  apply ae_of_all
  intro t
  rw [one_mul]
  apply V.smooth_right s (n := n-t.length)
  · intro w hw
    have H : (w++t).length = n := d hw
    rw [List.length_append] at H
    change w.length = _
    omega
  exact fun v hv w hw g => test v hv w hw t g

theorem fair_upper {a b n N : ℕ} {u : ℝ} (s : V.Smooth b u)
    (p : 0 < a) (g : 4*(N+128:ℝ) ≤ a*V.speed) (q : V.speed*(N+128:ℝ) ≤ 1/8)
    (k : a*V.speed*charge N ≤ 1)
    {W : Set Word} (d : W ⊆ duration n) (r : W ⊆ join (pass ↑(a+b:ℕ)) univ)
    (test : ∀ v ∈ pass a, ∀ w ∈ pass b, ∀ t : Word, v++w++t ∈ W → (v,t) ∈ V.Contest) :
    fairCoin.law.real W ≤ V.fee (a+b) n * (u * (contestConstant/(a*V.speed))) := by
  have E := V.stopped_price (a+b) d
  rw [inter_eq_self_of_subset_left r] at E
  rw [E]
  apply mul_le_mul_of_nonneg_left _ (V.fee_pos _ _).le
  exact (V.stopped_upper s d test).trans
    (mul_le_mul_of_nonneg_left (V.contest_bound p g q k) (V.smooth_nn s))

lemma stopped_lower {h n : ℕ} {u : ℝ} (up : 0 ≤ u) {W G : Set Word}
    (A : Set Word)
    (s : ∀ t ∈ G, u ≤ (V.through h).real (A ∩ duration (n-t.length)))
    (test : ∀ t ∈ G, ∀ v ∈ pass h, v ∈ A → v.length = n-t.length → v++t ∈ W) :
    u*V.experiment.real G ≤ (V.stopped h).real (appendEvent W) := by
  have E : V.experiment.real G = ((V.through h).prod V.experiment).real (univ ×ˢ G) := by
    rw [measureReal_prod_prod,probReal_univ,one_mul]
  rw [E,stopped,←one_mul (((V.through h).prod _).real (appendEvent _))]
  apply slice_right up zero_le_one
  apply ae_of_all
  intro t
  rw [one_mul]
  by_cases q : t ∈ G
  · simp only [mem_prod,mem_univ,true_and,q,ofPred_true,probReal_univ,mul_one]
    apply (s t q).trans
    exact V.through_mono fun v hv hw => test t q v hv hw.1 hw.2
  simp [q]

theorem fair_lower {h n : ℕ} {u : ℝ} (up : 0 ≤ u) {W G : Set Word}
    (d : W ⊆ duration n) (A : Set Word)
    (s : ∀ t ∈ G, u ≤ (V.through h).real (A ∩ duration (n-t.length)))
    (test : ∀ t ∈ G, ∀ v ∈ pass h, v ∈ A → v.length = n-t.length → v++t ∈ W) :
    V.fee h n * (u*V.experiment.real G) ≤ fairCoin.law.real W := by
  apply le_trans _ (measureReal_mono (show W ∩ join (pass h) univ ⊆ W from inter_subset_left) (fairCoin.finite ((duration_stop n).subset d)))
  rw [V.stopped_price h d]
  exact mul_le_mul_of_nonneg_left (V.stopped_lower up A s test) (V.fee_pos _ _).le

end Tilt
end KiwiLean.S0009
