import KiwiLean.R404.CutoffDyadic
import KiwiLean.R404.Dec23GPSWildcardCore

/-! # The unmarked wildcard implies two arms of each colour

The event charges no sites in the free hole. All four arms can
therefore be transferred from a favourable filling to the original
field after a one-layer trim. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSLocal
open Set MeasureTheory Filter KiwiLean.R398.Arm ArmMenger Switch Shore GPSScale

theorem physical_proper {t : ℕ} {w : Config} (h : physicalArms 0 t w) : w ∈ proper t := by
  have eq : shiftConfig 0 w = w := funext fun _ => by simp [shiftConfig]
  obtain ⟨A,loc⟩ := h
  rw [← eq]
  exact ⟨A,fun i _ hz => ⟨loc i hz,(A.colored i _ hz).1⟩⟩

theorem neutral_dom {s t : ℕ} (sp : 1 ≤ s) (wide : s+1 < t) (w : Config)
    (h : wildcard 0 s t w (fun _ => false)) : w ∈ neutral s t := by
  obtain ⟨v,allow,arm⟩ := h
  have cut : v ∈ phaseEvent 2 0 (s+1) t := shrink_inner (by omega) wide.le
    (proper_phase _ (physical_proper arm))
  apply (shell_reads 2 0 (s+1) t v w ?_).mp cut
  intro x hx
  by_contra ne
  exact Bool.false_ne_true (allow x (by simpa using hx.2) ne)

#print axioms neutral_dom
end KiwiLean.R404.Triangular.GPSLocal
