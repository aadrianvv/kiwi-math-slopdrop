import KiwiLean.R033.PhysicalTerminalConditioned
import KiwiLean.R033.SymmetricReverseWall

/-! Any sequence of original polynomial cutoffs tending to infinity
induces a clipped family of reverse histories. The symmetric wall uses
the original real width, without rounding it to a count of rows. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def terminalWall (s L η : ℝ) (h : ℕ) (t : ℝ) :=
  L * exp (-η * min (t - terminalStart h s) (s - t))

def symmetricPhysicalEvent (F : FBM.{0} (1/2)) (h : ℕ) (L η : ℝ) :=
  let f := fun t => L * exp (-η * min (t-log 2) (log ((h:ℝ)+2)-t))
  physicalSignedEvent F h (Icc (log 2) (log ((h:ℝ)+2))) f f

theorem terminalWall_cont (s L η : ℝ) (h : ℕ) : Continuous (terminalWall s L η h) := by
  unfold terminalWall
  fun_prop

theorem terminalWall_nonneg {s L η : ℝ} (lp : 0 ≤ L) {h : ℕ} (t : ℝ) :
    0 ≤ terminalWall s L η h t :=
  mul_nonneg lp (exp_pos _).le

theorem terminalWall_eventually (s L η : ℝ) {h : ℕ → ℕ} (large : Tendsto h atTop atTop)
    (r : ℝ) : ∀ᶠ n in atTop, EqOn (terminalWall s L η (h n)) (reverseEndWall s L η) (Ici r) := by
  filter_upwards [(terminalStart_small large s).eventually_le_atBot (2*r-s)] with n hn
  intro t ht
  change r ≤ t at ht
  rw [terminalWall,reverseEndWall,min_eq_right (by linarith only [hn,ht])]

theorem terminalWall_event (F : FBM.{0} (1/2)) (h : ℕ) (s L η : ℝ) :
    terminalEvent F h s (terminalWall s L η h) = symmetricPhysicalEvent F h L η := by
  have E : (fun t => terminalWall s L η h (t-terminalShift h s)) =
      fun t => L * exp (-η * min (t-log 2) (log ((h:ℝ)+2)-t)) := by
    funext t
    rw [terminalWall,terminalStart,terminalShift]
    congr 4 <;> ring
  unfold terminalEvent symmetricPhysicalEvent
  dsimp only
  rw [E]

theorem physical_terminal_windows (F : FBM.{0} (1/2)) {h : ℕ → ℕ}
    (big : Tendsto h atTop atTop) (h2 : ∀ n, 2 ≤ h n)
    (s : ℝ) {L : ℝ} (lp : 0 ≤ L) (η : ℝ) :
    ∃ P : ℕ → ProbabilityMeasure ReverseHistory, WindowHistories F P s
      (fun n => terminalStart (h n) s) (fun n => prefixCover (h n)) (terminalWall s L η ∘ h) := by
  have law (n : ℕ) :
      ∃ U : ProbabilityMeasure ReverseHistory,
      let l := terminalStart (h n) s
      let K := prefixCover (h n)
      let f := terminalWall s L η (h n)
      MeasurePreserving (reverseWindowHistory F l s K)
        (ProbabilityTheory.cond (reverseWindowMeasure F K) (reverseWindowEvent F l s K f))
        (U : Measure _) := by
    let l := terminalStart (h n) s
    let K := prefixCover (h n)
    let f := terminalWall s L η (h n)
    let W := reverseWindowMeasure F K
    let A := reverseWindowEvent F l s K f
    have mass : 0 < W.real A := reverseWindow_mass F (terminalStart_wide (h2 n) s)
      (terminalStart_cover (h n) s) (terminalWall_cont ..) (fun t _ => terminalWall_nonneg lp t)
    have nz : W A ≠ 0 := by
      intro z
      rw [measureReal_def,z,ENNReal.toReal_zero] at mass
      exact lt_irrefl _ mass
    let _ : IsProbabilityMeasure (ProbabilityTheory.cond W A) := cond_isProbabilityMeasure nz
    have m := reverseWindowHistory_meas F l s K
    exact ⟨⟨(ProbabilityTheory.cond W A).map _,(Measure.isProbabilityMeasure_map_iff
      m.aemeasurable).mpr inferInstance⟩,m,rfl⟩
  choose P hp using law
  exact ⟨P,fun n => terminalStart_wide (h2 n) s,fun n => terminalStart_cover _ _,
    terminalStart_small big s,fun _ => terminalWall_cont ..,
    fun _ t _ => terminalWall_nonneg lp t,hp⟩

#print axioms physical_terminal_windows
end KiwiLean.R033
