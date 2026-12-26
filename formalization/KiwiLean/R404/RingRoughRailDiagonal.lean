import KiwiLean.R404.RingRoughRailCorner

/-! The four single-quadrant bits of one diagonal query suffice on
any coupling. Their conjunctions, complements and disjunctions require
no additional limit assumptions. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {G : ℕ → ℝ → Config} {E F : Signal}

theorem Reads.neg (h : Reads G E) : Reads G (fun n => (E n)ᶜ) := by
  intro ε ep
  have eq (m n : ℕ) :
      errors (G m ⁻¹' (E m)ᶜ) (G n ⁻¹' (E n)ᶜ) = errors (G m ⁻¹' E m) (G n ⁻¹' E n) := by
    ext
    simp only [errors,Set.mem_union,Set.mem_sdiff,mem_preimage,mem_compl_iff]
    tauto
  simp only [eq]
  exact h ε ep

theorem Reads.congr (h : Reads G E) (eq : E =ᶠ[atTop] F) : Reads G F :=
  eventCauchy_congr (eq.symm.mono fun n e => congrArg (fun s => G n ⁻¹' s) e) h

theorem diagonal_reads (law : ∀ n, MeasurePreserving (G n) uniform (siteLaw critical))
    {w : Seam.Window} {c : ℕ → Site} {p q : Tile} {b : Bool} {t : Quadrant → Bool}
    (far : Remote p q) (diag : diagonal t)
    (work : ∀ v, Reads G (crossPiece w c (singleSide v) p q b)) :
    Reads G (crossPiece w c t p q b) := by
  let T (v : Quadrant) (n : ℕ) := G n ⁻¹' crossPiece w c (singleSide v) p q b n
  have formula := eventCauchy_formula uniform T work (fun f => ∃ v, t v = true ∧ f v = true)
  simp only [decide_eq_true_eq] at formula
  apply eventCauchy_approx
  intro ε ep
  obtain ⟨H,small⟩ := small_corner ep
  refine ⟨_,formula,?_⟩
  filter_upwards [far.apart H] with n gap
  let B := BoxArm (c n) 20 H ∪ BoxArmBlack (c n) 20 H
  refine (measureReal_mono (s₂:=G n ⁻¹' B) ?_).trans ?_
  · intro x mismatch
    by_contra clear
    have eq := diagonal_exact diag w c b n H (gap (c n)) (G n x) clear
    rcases mismatch with ⟨yes,no⟩ | ⟨yes,no⟩
    · exact no (eq.mp yes)
    exact no (eq.mpr yes)
  have ms : MeasurableSet B :=
    (boxArm_measurable ..).union (KiwiLean.R398.measurable_flipColors (boxArm_measurable ..))
  rw [(law n).measureReal_preimage ms.nullMeasurableSet]
  exact small _

#print axioms diagonal_reads
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
