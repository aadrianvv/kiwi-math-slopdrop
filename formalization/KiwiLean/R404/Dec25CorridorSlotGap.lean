import KiwiLean.R404.Dec25CorridorRegularPortAlternative
import KiwiLean.R404.Dec25CorridorSlotProjection

/-! Every non-pruned slot in a finite relay network has an objective
alternative in its actual child: the terminals are separated by a
common integer distance, or failure of the requested read has
exponentially small unconditional probability for either color. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set MeasureTheory KiwiLean.R398.Arm
open scoped Classical

theorem slot_gap_or_many {I:Type*}(D:Bool→Set Site)(P Q:Set Site)
    (side:I→Bool)(active:I→Prop)(c:I→Site)(X Y:Finset ℤ)
    {r w d:ℕ}(wide:r+d≤w)
    (F:∀b,FixedBy X Y (D b))(fp:FixedBy X Y P)(fq:FixedBy X Y Q)
    (space:separatedAt d P Q)
    (clear:∀i,active i→ offLevels X (c i).1 w ∧ offLevels Y (c i).2 w)
    (opp:∀i j,side j= !(side i)→active i→active j→Disjoint (boxAround (c j) r) (boxAround (c i) w)):
    ∀v:Slot I,usedSlot active side v→
      let S:=D (childSide side v)
      let A:=childLeft P (fun i=>boxAround (c i) r) v
      let B:=childRight Q (fun i=>boxAround (c i) r) v
      separatedAt d (A∩S) (B∩S) ∨ ∀col:Bool,
        (siteLaw critical).real (colourCross S A B col)ᶜ≤(1/2:ℝ)^(r+1):=by
  intro v used
  rcases v with b|i|j|⟨i,j⟩
  · exact .inl (fun u hu v hv=>space u hu.1 v hv.1)
  · obtain ⟨lx,ly⟩:=clear i used
    exact regular_port_alternative wide fp (F (side i)) lx ly
  · obtain ⟨lx,ly⟩:=clear j used
    exact regular_port_alternative_rev wide fq (F (!(side j))) lx ly
  obtain ⟨op,ai,aj⟩:=used
  left
  intro a pa b pb
  rw [latticeDist_comm]
  exact buffered_gate_gap wide (opp i j op ai aj) b pb.1 a pa.1

#print axioms slot_gap_or_many
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

