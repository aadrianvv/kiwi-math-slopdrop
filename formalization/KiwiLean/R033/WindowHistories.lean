import KiwiLean.R033.ReverseWindowTests
import KiwiLean.R033.ReverseLocalConvergence

/-! The conditioned law preserves the original real lower edge. Fixed
compact tests and the whole remaining left interval share one estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal MeasureTheory Topology

structure WindowHistories (F : FBM.{0} (1/2)) (P : ℕ → ProbabilityMeasure ReverseHistory)
    (s : ℝ) (l : ℕ → ℝ) (K : ℕ → ℕ) (g : ℕ → ℝ → ℝ) : Prop where
  wide : ∀ n, l n ≤ reverseClock s 1
  cover : ∀ n, reverseClock s (K n) ≤ l n
  grow : Tendsto l atTop atBot
  cont : ∀ n, Continuous (g n)
  pos : ∀ n, ∀ t ∈ Icc (l n) s, 0 ≤ g n t
  law : ∀ n, MeasurePreserving (reverseWindowHistory F (l n) s (K n))
    (ProbabilityTheory.cond (reverseWindowMeasure F (K n))
      (reverseWindowEvent F (l n) s (K n) (g n))) (P n : Measure _)

variable {F : FBM.{0} (1/2)} {P : ℕ → ProbabilityMeasure ReverseHistory}
    {s : ℝ} {l : ℕ → ℝ} {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}

theorem WindowHistories.comp (p : WindowHistories F P s l K g) {k : ℕ → ℕ}
    (mono : StrictMono k) :
    WindowHistories F (P ∘ k) s (l ∘ k) (K ∘ k) (g ∘ k) :=
  ⟨fun _ => p.wide _, fun _ => p.cover _, p.grow.comp mono.tendsto_atTop,
    fun _ => p.cont _,fun _ => p.pos _,fun _ => p.law _⟩

theorem WindowHistories.price (p : WindowHistories F P s l K g) (n m : ℕ)
    {B : Set C(ℝ,ℝ)} (mb : MeasurableSet B) :
    let A := reverseWindowEvent F (l n) s (K n) (g n)
    let W := reverseWindowMeasure F (K n)
    let Z := reverseWindowHistory F (l n) s (K n)
    ((P n).map (reverseAt m) : Measure C(ℝ,ℝ)).real B =
      W.real (A ∩ (fun w => Z w m) ⁻¹' B) / W.real A := by
  intro A W Z
  have push : MeasurePreserving (fun w => Z w m) (ProbabilityTheory.cond W A)
      ((P n).map (reverseAt m) : Measure _) :=
    (MeasurePreserving.mk (reverseAt_continuous m).measurable rfl).comp (p.law n)
  rw [← push.map_eq,measureReal_def,Measure.map_apply push.measurable mb,
    cond_apply' (push.measurable mb) W]
  simp only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv]
  exact mul_comm ..

theorem WindowHistories.test_prices {C ε : ℝ} (cp : 0 ≤ C) (bound : WindowHeightBound F C)
    (ep : 0 < ε) :
    ∃ j₀ D : ℝ, 0 ≤ j₀ ∧ 0 < D ∧ ∀ {P : ℕ → ProbabilityMeasure ReverseHistory}
      {s : ℝ} {l : ℕ → ℝ} {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}, WindowHistories F P s l K g →
      ∀ (i m : ℕ) (J : ℝ) (n : ℕ), j₀ ≤ J → l i ≤ reverseClock s m-J-n →
      ((P i).map (reverseAt m) : Measure C(ℝ,ℝ)).real
        (reverseTests (reverseClock s m) s J D (g i) (fun y t => y t) n)ᶜ ≤ ε := by
  obtain ⟨j₀,D,jp,dp,H⟩ := reverseWindow_tests cp bound ep
  refine ⟨j₀,D,jp,dp,?_⟩
  intro P s l K g p i m J n hj span
  have closed := reverseTests_closed (reverseClock s m) s J D (g i)
    (fun y : C(ℝ,ℝ) => ⇑y) (fun _ => by fun_prop) n
  rw [p.price i m closed.measurableSet.compl]
  exact H (p.wide i) (p.cover i) (g i) (p.cont i) (p.pos i) m J n hj span

#print axioms WindowHistories.test_prices
end KiwiLean.R033
