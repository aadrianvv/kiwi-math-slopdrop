import KiwiLean.P5a.CrossingBarrier
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Reverse marginal of the event chain. The skeleton interval is
fixed and observation barriers are refreshed, possibly from a
continuous distribution. No bounded-step assumption is needed. -/
namespace KiwiLean.P5a.Crossing
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
noncomputable section

/-- Value of a test function after one common-boundary transition.
At a reached endpoint the crossing is already stopped. -/
def nextTest (R d l u : ℝ) (f : ℝ → ℝ) : ℝ :=
  if d = 0 ∨ d = R then f d else
    gamble (min d l) (min (R-d) u) (f (d-min d l)) (f (d+min (R-d) u))

variable {R d δ l u : ℝ}

theorem next_mean (hd : 0 ≤ d) (hd' : d ≤ R) (hl : 0 < l) (hu : 0 < u) :
    nextTest R d l u id = d := by
  unfold nextTest
  split
  · rfl
  next h =>
    have hp := lt_of_le_of_ne hd (fun he ↦ h (.inl he.symm))
    have hq := lt_of_le_of_ne hd' (fun he ↦ h (.inr he))
    simpa only [id_eq,one_mul] using gamble_affine (lt_min hp hl)
      (lt_min (sub_pos.mpr hq) hu) d 1

theorem next_drop (hd : 0 ≤ d) (hd' : d ≤ R) (hl : 0 < l) (hu : 0 < u) (hδ : 0 < δ) :
    nextTest R d l u (alive R R δ) +
      (if 0 < d ∧ d < R ∧ δ ≤ l ∧ δ ≤ u then δ^2/2 else 0) ≤ alive R R δ d := by
  by_cases h : d = 0 ∨ d = R
  · have hn : ¬ (0 < d ∧ d < R ∧ δ ≤ l ∧ δ ≤ u) :=
      fun z ↦ h.elim z.1.ne' z.2.1.ne
    rw [nextTest,ite_eq_left h,ite_eq_right hn,add_zero]
  have hp := lt_of_le_of_ne hd (fun he ↦ h (.inl he.symm))
  have hq := lt_of_le_of_ne hd' (fun he ↦ h (.inr he))
  have hl' := lt_min hp hl
  have hu' := lt_min (sub_pos.mpr hq) hu
  rw [nextTest,ite_eq_right h]
  change launch R R δ d (min d l) (min (R-d) u) + _ ≤ _
  rw [alive,ite_eq_right h]
  split
  next hh =>
    apply le_sub_iff_add_le.mp
    refine launch_drop hd' hδ hl' hu' (min_le_left _ _) ?_ ?_
    · intro he
      rw [min_eq_left (le_of_not_gt (fun hn ↦
        (not_lt.mpr hh.2.2.1) (by rwa [min_eq_right hn.le] at he))),sub_self]
    · intro he
      have hR : R-d ≤ u := le_of_not_gt (fun hn ↦
        (not_lt.mpr hh.2.2.2) (by rwa [min_eq_right hn.le] at he))
      rw [min_eq_left hR]
      ring
  next =>
    rw [add_zero]
    exact launch_le (hd.trans hd') hl' hu' (min_le_left _ _)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {Y L U : ℕ → Ξ → ℝ} {q : ℝ}

def middle (Y : ℕ → Ξ → ℝ) (R : ℝ) (n : ℕ) : Set Ξ :=
  {ω | 0 < Y n ω ∧ Y n ω < R}

def safe (Y L U : ℕ → Ξ → ℝ) (R δ : ℝ) (n : ℕ) : Set Ξ :=
  {ω | 0 < Y n ω ∧ Y n ω < R ∧ δ ≤ L n ω ∧ δ ≤ U n ω}

/-- One-step marginal kernel identity plus the lower mass of launch
pairs with both sides ≥ δ. A new pair independent of the current
position with this probability q suffices. -/
structure EventLaw (ν : Measure Ξ) (Y L U : ℕ → Ξ → ℝ) (R δ q : ℝ) : Prop where
  width : 0 < R
  barrier : 0 < δ
  mass : 0 < q
  meas : ∀ n, Measurable (Y n)
  goodMeas : ∀ n, MeasurableSet (safe Y L U R δ n)
  bounds : ∀ n, ∀ᵐ ω ∂ν, 0 ≤ Y n ω ∧ Y n ω ≤ R ∧ 0 < L n ω ∧ 0 < U n ω
  fresh : ∀ n, q * ν.real (middle Y R n) ≤ ν.real (safe Y L U R δ n)
  step : ∀ n (f : ℝ → ℝ), Measurable f → (∃ C : ℝ, ∀ z, 0 ≤ z → z ≤ R → 0 ≤ f z ∧ f z ≤ C) →
    Integrable (fun ω ↦ f (Y n ω)) ν ∧
    Integrable (fun ω ↦ nextTest R (Y n ω) (L n ω) (U n ω) f) ν ∧
    (∫ ω, f (Y (n+1) ω) ∂ν) = ∫ ω, nextTest R (Y n ω) (L n ω) (U n ω) f ∂ν

namespace EventLaw
variable (h : EventLaw ν Y L U R δ q)
include h

omit [IsProbabilityMeasure ν] in
theorem mean (n : ℕ) : Integrable (Y n) ν ∧ (∫ ω, Y n ω ∂ν) = ∫ ω, Y 0 ω ∂ν := by
  have H := fun i ↦ h.step i id measurable_id ⟨R,fun _ ha hb ↦ ⟨ha,hb⟩⟩
  refine ⟨(H n).1,?_⟩
  induction n with
  | zero => rfl
  | succ i ih =>
    refine (H i).2.2.trans ((integral_congr_ae ?_).trans ih)
    filter_upwards [h.bounds i] with ω hw
    exact next_mean hw.1 hw.2.1 hw.2.2.1 hw.2.2.2

theorem duration (n : ℕ) :
    q * (δ^2/2) * (∑ i ∈ range n, ν.real (middle Y R i)) ≤ R^2 + δ^2 := by
  let f := alive R R δ
  have hm : Measurable f := by
    unfold f alive strip
    apply Measurable.ite
    · exact (measurableSet_singleton (0:ℝ)).union (measurableSet_singleton R)
    · exact measurable_const
    · fun_prop
  have hb (z : ℝ) (hz : 0 ≤ z) (_ : z ≤ R) : 0 ≤ f z ∧ f z ≤ R^2+δ^2 := by
    unfold f alive
    split
    · exact ⟨le_rfl,by positivity⟩
    exact ⟨(sq_nonneg _).trans (strip_range h.width.le hz).1,(strip_range h.width.le hz).2⟩
  have H := fun i ↦ h.step i f hm ⟨_,hb⟩
  let V (i : ℕ) := ∫ ω, f (Y i ω) ∂ν
  have hv (i : ℕ) : 0 ≤ V i := integral_nonneg_of_ae
    ((h.bounds i).mono fun _ hw ↦ (hb _ hw.1 hw.2.1).1)
  have h₀ : V 0 ≤ R^2+δ^2 := by
    have H₀ := integral_mono_ae (H 0).1 (integrable_const (R^2+δ^2))
      ((h.bounds 0).mono fun _ hw ↦ (hb _ hw.1 hw.2.1).2)
    rwa [integral_const,probReal_univ,one_smul] at H₀
  refine strip_visits hv h₀ (fun i ↦ ?_) n
  let W := (safe Y L U R δ i).indicator (fun _ ↦ δ^2/2)
  have hi : Integrable W ν := (integrable_const _).indicator (h.goodMeas i)
  have hh := integral_mono_ae ((H i).2.1.add hi) (H i).1 (by
    filter_upwards [h.bounds i] with ω hw
    change nextTest R (Y i ω) (L i ω) (U i ω) f + W ω ≤ f (Y i ω)
    have hz := next_drop hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 h.barrier
    unfold W
    by_cases hgood : ω ∈ safe Y L U R δ i
    · rw [Set.indicator_of_mem hgood]
      change 0 < Y i ω ∧ Y i ω < R ∧ δ ≤ L i ω ∧ δ ≤ U i ω at hgood
      rw [ite_eq_left hgood] at hz
      exact hz
    · rw [Set.indicator_of_notMem hgood]
      change ¬ (0 < Y i ω ∧ Y i ω < R ∧ δ ≤ L i ω ∧ δ ≤ U i ω) at hgood
      rw [ite_eq_right hgood] at hz
      exact hz)
  have hw : (∫ ω, W ω ∂ν) = ν.real (safe Y L U R δ i) * (δ^2/2) := by
    unfold W
    rw [integral_indicator_const _ (h.goodMeas i),smul_eq_mul]
  simp only [Pi.add_apply] at hh
  rw [integral_add (H i).2.1 hi,hw,← (H i).2.2] at hh
  unfold V
  linarith only [hh,mul_le_mul_of_nonneg_right (h.fresh i) (by positivity : 0 ≤ δ^2/2)]

theorem remaining :
    Tendsto (fun n ↦ ν.real (middle Y R n)) atTop (𝓝 0) := by
  have hs : Summable (fun n ↦ ν.real (middle Y R n)) :=
    summable_of_sum_range_le (c := (R^2+δ^2)/(q*(δ^2/2))) (fun _ ↦ measureReal_nonneg)
      (fun n ↦ (le_div_iff₀ (mul_pos h.mass (by have := h.barrier; positivity))).mpr
        ((mul_comm _ _).le.trans (h.duration n)))
  exact hs.tendsto_atTop_zero

theorem exit_bounds (n : ℕ) :
    (∫ ω, Y 0 ω ∂ν) - R * ν.real (middle Y R n) ≤ R * ν.real {ω | Y n ω = R} ∧
    R * ν.real {ω | Y n ω = R} ≤ ∫ ω, Y 0 ω ∂ν := by
  let B := {ω | Y n ω = R}
  let A := middle Y R n
  let f (E : Set Ξ) := E.indicator (fun _ ↦ R)
  have hb : MeasurableSet B := measurableSet_eq_fun (h.meas n) measurable_const
  have ha : MeasurableSet A := (measurableSet_lt measurable_const (h.meas n)).inter
    (measurableSet_lt (h.meas n) measurable_const)
  have hi {E : Set Ξ} (he : MeasurableSet E) : Integrable (f E) ν :=
    (integrable_const _).indicator he
  have he {E : Set Ξ} (he : MeasurableSet E) : (∫ ω, f E ω ∂ν) = R * ν.real E := by
    unfold f
    rw [integral_indicator_const _ he,smul_eq_mul,mul_comm]
  have hw : ∀ᵐ ω ∂ν, f B ω ≤ Y n ω ∧ Y n ω ≤ f B ω + f A ω := by
    filter_upwards [h.bounds n] with ω ho
    rcases ho.2.1.eq_or_lt with hz | hz
    · have hnot : ω ∉ A := fun hw ↦ hz.not_lt hw.2
      rw [show f B ω = R from Set.indicator_of_mem (show ω ∈ B from hz) _,show f A ω = 0 from
        Set.indicator_of_notMem hnot _,hz,add_zero]
      exact ⟨le_rfl,le_rfl⟩
    rw [show f B ω = 0 from Set.indicator_of_notMem (show ω ∉ B from hz.ne) _,zero_add]
    refine ⟨ho.1,?_⟩
    rcases ho.1.eq_or_lt with h₀ | h₀
    · have hnot : ω ∉ A := fun hw ↦ h₀.not_lt hw.1
      rw [show f A ω = 0 from Set.indicator_of_notMem hnot _,h₀]
    rw [show f A ω = R from Set.indicator_of_mem (show ω ∈ A from ⟨h₀,hz⟩) _]
    exact hz.le
  have h₁ := integral_mono_ae (hi hb) (h.mean n).1 (hw.mono fun _ hw ↦ hw.1)
  have h₂ := integral_mono_ae (h.mean n).1 ((hi hb).add (hi ha)) (hw.mono fun _ hw ↦ hw.2)
  rw [he hb,(h.mean n).2] at h₁
  simp only [Pi.add_apply] at h₂
  rw [integral_add (hi hb) (hi ha),he hb,he ha,(h.mean n).2] at h₂
  exact ⟨sub_le_iff_le_add.mpr h₂,h₁⟩

/-- All fresh launch laws preserving positive probability of two
moderate sides give the same upper-exit marginal, even with arbitrary
dependence otherwise. -/
theorem projection :
    Tendsto (fun n ↦ ν.real {ω | Y n ω = R}) atTop (𝓝 ((∫ ω, Y 0 ω ∂ν)/R)) := by
  have ht : Tendsto (fun n ↦ R * ν.real (middle Y R n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.remaining.const_mul R
  have hl : Tendsto (fun n ↦ (∫ ω, Y 0 ω ∂ν) - R * ν.real (middle Y R n))
      atTop (𝓝 (∫ ω, Y 0 ω ∂ν)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := ∫ ω, Y 0 ω ∂ν)).sub ht
  have hh : Tendsto (fun n ↦ R * ν.real {ω | Y n ω = R}) atTop (𝓝 (∫ ω, Y 0 ω ∂ν)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun i ↦ (h.exit_bounds i).1) (fun i ↦ (h.exit_bounds i).2)
  simpa only [mul_div_cancel_left₀ _ h.width.ne'] using hh.div_const R

theorem fair (hmid : (∫ ω, Y 0 ω ∂ν) = R/2) :
    Tendsto (fun n ↦ ν.real {ω | Y n ω = R}) atTop (𝓝 (1/2)) := by
  have hh : (∫ ω, Y 0 ω ∂ν)/R = 1/2 := by rw [hmid]; have := h.width; field_simp
  rw [← hh]
  exact h.projection

end EventLaw
#print axioms EventLaw.duration
#print axioms EventLaw.projection
#print axioms EventLaw.fair
end
end KiwiLean.P5a.Crossing
