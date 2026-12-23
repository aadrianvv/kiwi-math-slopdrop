import KiwiLean.R412.SearchCanonicalTrial
import KiwiLean.R412.CatalogueSignals

/-! Read the actual table of rational strips, scores, channels and peak at
the printed vertices, from exactly the accepted array whose columns were
permuted. This is purely deterministic and applies even to infeasible arrays. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
noncomputable section
namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Bump.Exact Perturbation Perturbation.Exact
variable {X J I B L E : Type} [Fintype L] [Fintype X] [DecidableEq X] [Fintype E] [Fintype J]
  [Fintype I] [Nonempty I] [DecidableEq L] (R : Scheme X J I B L E)
  {m : ℕ} (Jc : R.sheet.Columns ≃ Fin m) (xs : List X) (y : Point m)

abbrev canonicalPoint := R.sheet.movePoint Jc R.trialIndices y

omit [DecidableEq X] in
theorem listed_strip (j : Fin (R.N+1)) (e : E) :
    (R.listedTables Jc xs).strip y j e=R.tables.strip (R.canonicalPoint Jc y) j e := by
  unfold Tables.strip
  congr 1
  · funext a b;exact (R.sheet.move_read Jc R.trialIndices y _).symm
  · funext a b;exact (R.sheet.move_read Jc R.trialIndices y _).symm

theorem listed_score (M : ℕ) (D t : ℚ) (raw : E→X→ℚ) :
    (R.listedTables Jc xs).score M D t raw y=R.tables.score M D t raw (R.canonicalPoint Jc y) := by
  funext e x
  have p (j : Fin (R.N+1)) (a : Bool) :
      (R.listedTables Jc xs).part M y e j a x=R.tables.part M (R.canonicalPoint Jc y) e j a x := by
    unfold Tables.part;rw [R.listed_strip Jc xs y j e];rfl
  unfold Tables.score Tables.pulse
  simp only [p]
  rfl

theorem listed_signals (M l : ℕ) (D t : ℚ) (raw : E→X→ℚ) (forb : E→Finset X):
    signals (R.listedTables Jc xs) M l D t raw forb y=
      signals R.tables M l D t raw forb (R.canonicalPoint Jc y) := by
  unfold signals;rw [R.listed_score Jc xs y];rfl

def canonicalReport (r : Report X E R.M m) : R.Output :=
  ⟨R.canonicalPoint Jc r.y,r.tower,r.charge,r.d,r.S⟩

variable [DecidableEq B] [DecidableEq E] (C : R.Catalogue) (A : R.Trial)

/-- The scored signals in the original on-tape report (not a rerun) feed
its own canonical trial’s geometrical `Reads`; no report equality is assumed. -/
theorem listed_reads (H : R.LocalTests) {raw : E→X→ℚ} {u : X→Bool}
    (hr : ∀ e x,(raw e x:ℝ)=(R.ruler e).ρ x) (hu : ∀x,u x=true ↔ R.aux x)
    (h : A.y=R.canonicalPoint Jc y) :
    A.Reads (signals (R.listedTables Jc xs) R.M (levels (Fintype.card X)) R.D
      (ampScale R.Δ R.M) raw (C.menu raw u).forbidden y) := by
  rw [R.listed_signals Jc xs y,←h]
  exact C.reads hr hu A H

#print axioms listed_signals
#print axioms listed_reads
end KiwiLean.R412.Routing.Scheme
