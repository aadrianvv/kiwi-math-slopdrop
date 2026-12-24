import KiwiLean.R190.BirthRecords
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Prod.Lex.Basic

/-!
# R190 §5: reconstruct reflecting ordinal coordinates from records

Along a fixed record, recurse on its earlier-record suffix for the
coordinates of the chosen trace. Append local coordinates with the
previous stage compared first. They force a comparison of stages
because the local dimension is positive. The same-stage case uses its
local coloring; the earlier-stage case uses the genuine trace (3).
-/

set_option autoImplicit false

universe u v

namespace KiwiLean.R190

open Order

namespace BirthRecordInputs

variable {P : ℕ → Type u} [∀ n, Preorder (P n)] {S : ContinuousOrdinalStages.{u, v} P}
variable (I : BirthRecordInputs S)

abbrev RecordFiber (n : ℕ) (r : BirthRecord) := {x : P n // I.record n x = r}

/-- A coordinate on a named layer, with its common color and
dimension written explicitly. -/
private noncomputable def stageOrdinal (n : ℕ) (a : Ordinal.{v}) (k d : ℕ)
    (x : S.layer a n) (label : (I.localColoring n a).color x = k)
    (dim : (I.localColoring n a).dimension k = d) (j : Fin d) : Ordinal.{u} :=
  (I.localColoring n a).coordinates k ⟨x, label⟩ (Fin.cast dim.symm j)

private theorem le_of_stageOrdinals_of_equal {n : ℕ} {a b : Ordinal.{v}} {k d : ℕ}
    (sameStage : a = b) (x : S.layer a n) (y : S.layer b n)
    (labelX : (I.localColoring n a).color x = k) (labelY : (I.localColoring n b).color y = k)
    (dimX : (I.localColoring n a).dimension k = d) (dimY : (I.localColoring n b).dimension k = d)
    (compares : ∀ j, I.stageOrdinal n a k d x labelX dimX j ≤
      I.stageOrdinal n b k d y labelY dimY j) : x.1 ≤ y.1 := by
  subst b
  refine (I.localColoring n a).reflects k ⟨x, labelX⟩ ⟨y, labelY⟩ ?_
  intro j
  simpa [stageOrdinal] using compares (Fin.cast dimX j)

private noncomputable def earlierPoint {n k d : ℕ} {prior : BirthRecord}
    (x : I.RecordFiber n (.step k d prior)) : I.RecordFiber (n + 1) prior :=
  ⟨I.traces.traceNode n x.1 (I.birth_ne_zero_of_record_step x.2), (I.step_fields x.2).2.2⟩

private noncomputable def precedingStage {n k d : ℕ} {prior : BirthRecord}
    (x : I.RecordFiber n (.step k d prior)) : Ordinal.{v} :=
  S.prevBirth n x.1 (I.birth_ne_zero_of_record_step x.2)

private theorem local_point_color {n k d : ℕ} {prior : BirthRecord}
    (x : I.RecordFiber n (.step k d prior)) :
    (I.localColoring n (I.precedingStage x)).color
      (localPoint n x.1 (I.birth_ne_zero_of_record_step x.2)) = k :=
  (I.step_fields x.2).1

private theorem local_color_dimension {n k d : ℕ} {prior : BirthRecord}
    (x : I.RecordFiber n (.step k d prior)) :
    (I.localColoring n (I.precedingStage x)).dimension k = d := by
  have sameLabel := congrArg (I.localColoring n (I.precedingStage x)).dimension (I.local_point_color x)
  exact sameLabel.symm.trans (I.step_fields x.2).2.1

private noncomputable def stepOrdinal {n k d : ℕ} {prior : BirthRecord}
    (x : I.RecordFiber n (.step k d prior)) (j : Fin d) : Ordinal.{u} :=
  I.stageOrdinal n (I.precedingStage x) k d
    (localPoint n x.1 (I.birth_ne_zero_of_record_step x.2))
    (I.local_point_color x) (I.local_color_dimension x) j

private noncomputable def stepPair {n k d : ℕ} {prior : BirthRecord} (j : Fin d)
    (x : I.RecordFiber n (.step k d prior)) : Ordinal.{v} ×ₗ Ordinal.{u} :=
  toLex (I.precedingStage x, I.stepOrdinal x j)

/-- The rank-rebased lexicographic coordinates and the earlier-node
coordinates are concatenated along the finite record. -/
noncomputable def recordCoordinates (r : BirthRecord) (n : ℕ) :
    I.RecordFiber n r → Fin r.dimension → Ordinal.{u} :=
  match r with
  | .terminal _ => fun _ _ => 0
  | .step _ _ prior => fun x =>
    Fin.append (recordCoordinates prior (n + 1) (I.earlierPoint x))
      (fun j => coordinateRank (I.stepPair j) x)

theorem recordCoordinates_reflect (r : BirthRecord) (n : ℕ) :
    ∀ x y : I.RecordFiber n r,
      (∀ j, I.recordCoordinates r n x j ≤ I.recordCoordinates r n y j) → x.1 ≤ y.1 := by
  induction r generalizing n with
  | terminal k =>
    intro x y _
    exact le_of_eq (I.terminal_unique x.2 y.2)
  | step k d prior ih =>
    intro x y compares
    have earlierLE : (I.earlierPoint x).1 ≤ (I.earlierPoint y).1 := by
      apply ih (n + 1) (I.earlierPoint x) (I.earlierPoint y)
      intro j
      simpa only [recordCoordinates, Fin.append_left] using compares (Fin.castAdd d j)
    have lexLE (j : Fin d) : I.stepPair j x ≤ I.stepPair j y := by
      apply coordinateRank_reflects
      simpa only [recordCoordinates, Fin.append_right] using compares (Fin.natAdd prior.dimension j)
    have stageLE : I.precedingStage x ≤ I.precedingStage y :=
      (Prod.Lex.toLex_le_toLex'.mp (lexLE ⟨0, I.step_dimension_pos x.2⟩)).1
    rcases stageLE.eq_or_lt with same | strict
    · exact I.le_of_stageOrdinals_of_equal same
        (localPoint n x.1 (I.birth_ne_zero_of_record_step x.2))
        (localPoint n y.1 (I.birth_ne_zero_of_record_step y.2))
        (I.local_point_color x) (I.local_point_color y)
        (I.local_color_dimension x) (I.local_color_dimension y)
        (fun j => (Prod.Lex.toLex_le_toLex'.mp (lexLE j)).2 same)
    · have xNonzero := I.birth_ne_zero_of_record_step x.2
      have yNonzero := I.birth_ne_zero_of_record_step y.2
      apply I.traces.le_of_traceNode_le_of_birth_lt xNonzero yNonzero ?_ earlierLE
      rw [S.birth_eq_succ_prev xNonzero, S.birth_eq_succ_prev yNonzero]
      exact succ_lt_succ strict

private noncomputable def recordOfCode : ℕ → BirthRecord :=
  Function.invFun BirthRecord.code

private theorem recordOfCode_code (r : BirthRecord) : recordOfCode r.code = r :=
  Function.leftInverse_invFun BirthRecord.code_injective r

private theorem record_eq_of_code_eq {n c : ℕ} {x : P n} (eq : (I.record n x).code = c) :
    I.record n x = recordOfCode c := by
  rw [← eq, recordOfCode_code]

/-- The color records provide a genuine countable partition, with a
positive finite number of jointly reflecting ordinal coordinates per
fiber at each level. -/
noncomputable def coloring (n : ℕ) : FiniteOrdinalColoring (P n) where
  color := fun x => (I.record n x).code
  dimension := fun c => (recordOfCode c).dimension
  positive := fun c => (recordOfCode c).dimension_pos
  coordinates := fun c x => I.recordCoordinates (recordOfCode c) n
    ⟨x.1, I.record_eq_of_code_eq x.2⟩
  reflects := fun c x y => I.recordCoordinates_reflect (recordOfCode c) n
    ⟨x.1, I.record_eq_of_code_eq x.2⟩ ⟨y.1, I.record_eq_of_code_eq y.2⟩

end BirthRecordInputs
end KiwiLean.R190
