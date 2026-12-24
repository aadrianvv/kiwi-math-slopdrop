import KiwiLean.R412.TapeOutcome

/-!
# R412: the adaptive solver on the concrete matrix

The hidden interpolation, lift and volume data are used only
to prove correctness of the tape execution. They supply a real
matrix witness independently of the adaptive LP point. Rebuild
the aligned model at every feasible point using the same tables.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Adaptive.ExactLP Bump Bump.Exact Bump.Clock.ExactClock

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  [DecidableEq X]
  {Y : Type*} [MetricSpace Y] {F : Interpolation R.graph Y} {T : Host Y E}

namespace Program

theorem supplies (H : R.LocalTests) (G : R.sheet.Data F R.b) (x : X) :
    R.SuppliesKit := by
  intro y hy
  have A := H.toChecks.schedule x
  obtain ⟨C,O⟩ := A.prepare G hy
  obtain ⟨C',O'⟩ := O.align A hy
  exact ⟨C',H.tables_match.models O',O'.input,O'.coor,O'.vertices,O'.values,O'⟩

theorem performs [MeasurableSpace Y] [BorelSpace Y]
    (H : R.LocalTests) (G : R.sheet.Data F R.b) (U : R.sheet.Transport F T) (x : X) :
    Performs R x := by
  let _ : Nonempty X := ⟨x⟩
  let S := R.sheet
  have hp := supplies H G x
  unfold SuppliesKit at hp
  have hb := H.toChecks.bits x
  have hd := R.sheet.size_pos
  have hn := Fintype.card_pos (α := X)
  have ho : ∀ i : R.sheet.Rows (m := R.sheet.size), i ∈ univ.toList := by simp
  obtain ⟨w,hw,hbase⟩ := U.witness G
  refine performs_of_output ?_ ?_
  · exact hp.half ho (S.boxed S.indices) hb hbase hw hd (ScaleTable.depth_pos R.b hn)
      (ScaleTable.cardinal R.b) x (pos R x) (le_refl (steps R))
  intro u s hs
  obtain ⟨hy,hprec,hcost,A,ha,hout⟩ := hp.solved ho (S.boxed S.indices) hb hbase hw hd
    (x := x) (hm := pos R x) (T := steps R) (u := u) hs
  rw [R.sheet.rows_card] at hprec
  rw [length_toList,card_univ,R.sheet.rows_card] at hcost
  exact ⟨hcost,denotes H.toChecks s hy hprec ha hout⟩

end Program
end KiwiLean.R412.Routing.Scheme
