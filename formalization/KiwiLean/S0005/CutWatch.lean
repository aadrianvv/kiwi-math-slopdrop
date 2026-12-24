import KiwiLean.S0005.CutAnnulus
import KiwiLean.S0005.CutGerm

/-! # Countable tests for avoidance on a closed interval -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory Set TopologicalSpace Filter
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ} {s t T R : ℝ} {A B : Set Ω}

def sample (s t : ℝ) : Set ℝ :=
  if h : s ≤ t then
    let : Nonempty (Icc s t) := ⟨s,le_rfl,h⟩
    range (fun n => (denseSeq (Icc s t) n : ℝ))
  else ∅

theorem sample_sub (s t : ℝ) : sample s t ⊆ Icc s t := by
  unfold sample
  split
  · exact range_subset_iff.mpr fun _ => Subtype.property _
  · exact empty_subset _

theorem sample_countable (s t : ℝ) : (sample s t).Countable := by
  unfold sample
  split
  · exact countable_range _
  · exact countable_empty

def watch (W : ℝ → Ω → ℂ) (R s t : ℝ) := away W (6/5*R) (sample s t)

theorem watch_past (W : ℝ → Ω → ℂ) (R : ℝ) (hs : 0 ≤ s) (t : ℝ) :
    Past W t (watch W R s t) := by
  let B : Set (ℝ → ℂ) := {w | ∀ u ∈ sample s t, 6/5*R ≤ ‖w u‖^2}
  have m : MeasurableSet B := by
    simp only [B,ofPred_forall]
    exact MeasurableSet.biInter (sample_countable s t)
      fun u _ => measurableSet_le measurable_const (by fun_prop)
  refine ⟨B,m,?_⟩
  ext ω
  have e (u : ℝ) (hu : u ∈ sample s t) : history W t ω u = W u ω := by
    have mem := sample_sub s t hu
    simp [history,min_eq_right mem.2,max_eq_right (hs.trans mem.1)]
  simp +contextual [B,watch,away,e]

theorem watch_iff {ω : Ω} (hs : 0 ≤ s) (ht : t ≤ 1)
    (c : ContinuousOn (fun u => W u ω) (Icc (0:ℝ) 1)) :
    ω ∈ watch W R s t ↔ ∀ u ∈ Icc s t, 6/5*R ≤ ‖W u ω‖^2 := by
  refine ⟨fun h u hu => ?_,fun h u hu => h u (sample_sub s t hu)⟩
  let : Nonempty (Icc s t) := ⟨u,hu⟩
  have a : Continuous (fun x : Icc s t => ‖W x ω‖^2) :=
    (continuousOn_iff_continuous_domRestrict.mp (c.mono (Icc_subset_Icc hs ht))).norm.pow 2
  apply (denseRange_denseSeq (Icc s t)).induction_on
    (p:=fun x => 6/5*R ≤ ‖W x ω‖^2) ⟨u,hu⟩ (isClosed_le continuous_const a)
  intro n
  apply h
  unfold sample
  rw [dite_eq_left (hu.1.trans hu.2)]
  exact mem_range_self n

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem watch_upper (h : Brownian μ W) (hs : 0 ≤ s) (hst : 2*s ≤ T) (ht : T ≤ 1)
    (hr : 0 < R) (p : Past W s A)
    (start : ∀ ω ∈ A, ‖W s ω‖^2 ≤ 16*R)
    (sub : ∀ᵐ ω ∂μ, ω ∈ B → ω ∈ A ∩ watch W R s T) :
    μ.real B * (Real.log (T/R) - 1) ≤ μ.real A * 386 := by
  let C := {ω | ω ∈ B ∧ ω ∈ A ∩ watch W R s T ∧
    ContinuousOn (fun u => W u ω) (Icc (0:ℝ) 1)}
  have eq : B =ᵐ[μ] C := by
    filter_upwards [sub,h.continuous] with ω sb c
    exact propext ⟨fun b => ⟨b,sb b,c⟩,fun b => b.1⟩
  have e : μ.real B = μ.real C := congrArg ENNReal.toReal (measure_congr eq)
  rw [e]
  apply escape_upper h hs hst ht hr p (fun _ hw => hw.2.1.1) start
  intro ω hw u hu
  linarith [(watch_iff hs ht hw.2.2).mp hw.2.1.2 u hu]

#print axioms watch_upper
end KiwiLean.S0005.Cut
