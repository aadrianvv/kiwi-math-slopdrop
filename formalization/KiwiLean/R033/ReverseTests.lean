import KiwiLean.R033.ReverseShave
import KiwiLean.R033.ReverseEnvelope
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Expanding finite windows suffice to prove the good suffix bounds on
the limiting half line. Only fixed-time continuity of the suffix readout
is used, and no continuity of the probability of touching a wall. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal Topology

variable {Y : Type*} [TopologicalSpace Y]

def reverseTests (s hi J D : ℝ) (f : ℝ → ℝ) (y : Y → ℝ → ℝ) (n : ℕ) : Set Y :=
  {z | (∀ t ∈ Icc s hi, |y z t| ≤ reverseEnvelope D s t) ∧
    (∀ t ∈ Icc (s-J) s, y z t ≤ f t + D) ∧
    (∀ t ∈ Icc (s-J-n) (s-J), y z t ≤ f t - exp ((t-s)/2))}

theorem reverseTests_closed (s hi J D : ℝ) (f : ℝ → ℝ) (y : Y → ℝ → ℝ)
    (cy : ∀ t, Continuous (fun z => y z t)) (n : ℕ) :
    IsClosed (reverseTests s hi J D f y n) := by
  unfold reverseTests
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le (cy t).abs continuous_const).inter
    ((isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le (cy t) continuous_const).inter
      (isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le (cy t) continuous_const))

omit [TopologicalSpace Y] in
theorem reverseTests_exhaust (s hi J D : ℝ) (f : ℝ → ℝ) (y : Y → ℝ → ℝ) :
    (⋂ n, reverseTests s hi J D f y n) =
      {z | goodReverseSuffix s hi J D (1/2) f (y z)} := by
  ext z
  rw [mem_iInter]
  constructor
  · intro h
    refine ⟨(h 0).1,(h 0).2.1,fun t ht => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_ge (s-J-t)
    exact (h n).2.2 t ⟨by linarith only [hn],ht⟩
  · intro h n
    exact ⟨h.1,h.2.1,fun t ht => h.2.2 t ht.2⟩

variable [MeasurableSpace Y] [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]

theorem reverseTests_limit {P : ℕ → ProbabilityMeasure Y} {μ : ProbabilityMeasure Y}
    (weak : Tendsto P atTop (𝓝 μ)) (s hi J D : ℝ) (f : ℝ → ℝ) (y : Y → ℝ → ℝ)
    (cy : ∀ t, Continuous (fun z => y z t)) (p : ℝ≥0∞)
    (mass : ∀ n : ℕ, ∀ᶠ k in atTop, p ≤ (P k : Measure Y) (reverseTests s hi J D f y n)) :
    p ≤ (μ : Measure Y) {z | goodReverseSuffix s hi J D (1/2) f (y z)} := by
  let S := reverseTests s hi J D f y
  have closed := reverseTests_closed s hi J D f y cy
  have mono : Antitone S := by
    intro i j ij z hz
    refine ⟨hz.1,hz.2.1,fun t ht => hz.2.2 t ⟨?_,ht.2⟩⟩
    exact (sub_le_sub_left (Nat.cast_le.mpr ij) _).trans ht.1
  have bound (n) : p ≤ (μ : Measure Y) (S n) := by
    by_contra! h
    have hh := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto weak (closed n)
    obtain ⟨k,hk,ge⟩ := ((eventually_lt_of_limsup_lt (hh.trans_lt h)).and (mass n)).exists
    exact hk.not_ge ge
  rw [← reverseTests_exhaust]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_measure_iInter_atTop
    (fun n => (closed n).measurableSet.nullMeasurableSet) mono
    ⟨0,measure_ne_top (μ : Measure Y) _⟩) (Eventually.of_forall bound)

#print axioms reverseTests_limit
end KiwiLean.R033
