import KiwiLean.R404.Dec25CorridorChildPortGap
import KiwiLean.R404.Dec25CorridorCrossCover
import KiwiLean.R404.Dec25CorridorMeasurableCross
import KiwiLean.R398.ArmDomain

/-! A buffered relay introduces no new degenerate terminal tests. In a
rectangular child a port and a patch have a uniform genuine gap or share
an entire lattice segment. Even an empty clipped patch gives a vacuous
gap. The verdict holds simultaneously for both colors; it is not an
independence claim for intersecting relay paths. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set MeasureTheory KiwiLean.R398.Arm
open scoped Classical

private theorem fixed_dichotomy {P:Set Site}{X Y:Finset ℤ}{c:Site}{w:ℕ}
    (fp:FixedBy X Y P)(x:offLevels X c.1 w)(y:offLevels Y c.2 w):
    boxAround c w⊆P ∨ Disjoint P (boxAround c w):=by
  by_cases hit:c∈P
  · exact .inl (fun _ hz=>(stable_tile fp x y hz).mpr hit)
  exact .inr (disjoint_left.mpr (fun z hz near=>hit ((stable_tile fp x y near).mp hz)))

theorem regular_port_alternative {P D:Set Site}{X Y:Finset ℤ}{c:Site}{r w d:ℕ}
    (wide:r+d≤w)(fp:FixedBy X Y P)(fd:FixedBy X Y D)
    (x:offLevels X c.1 w)(y:offLevels Y c.2 w):
    separatedAt d (P∩D) (boxAround c r∩D) ∨ ∀col:Bool,
      (siteLaw critical).real (colourCross D P (boxAround c r) col)ᶜ≤(1/2:ℝ)^(r+1):=by
  rcases fixed_dichotomy (fp.inter fd) x y with together|miss
  · right
    intro col
    rw [←portLine_card c r]
    apply overlapping_banks (p:=critical) rfl
    intro z hz
    have pr:= (portLine_same_rail hz).2
    have all:=together ((show latticeDist c z≤r from pr).trans (show r≤w by omega))
    exact ⟨all.2,all.1,pr⟩
  left
  exact fun a pa b hb=>buffered_gate_gap wide miss a pa b hb.1

theorem regular_port_alternative_rev {P D:Set Site}{X Y:Finset ℤ}{c:Site}{r w d:ℕ}
    (wide:r+d≤w)(fp:FixedBy X Y P)(fd:FixedBy X Y D)
    (x:offLevels X c.1 w)(y:offLevels Y c.2 w):
    separatedAt d (boxAround c r∩D) (P∩D) ∨ ∀col:Bool,
      (siteLaw critical).real (colourCross D (boxAround c r) P col)ᶜ≤(1/2:ℝ)^(r+1):=by
  rcases fixed_dichotomy (fp.inter fd) x y with together|miss
  · right
    intro col
    rw [←portLine_card c r]
    apply overlapping_banks (p:=critical) rfl
    intro z hz
    have pr:=(portLine_same_rail hz).2
    have all:=together ((show latticeDist c z≤r from pr).trans (show r≤w by omega))
    exact ⟨all.2,pr,all.1⟩
  left
  intro a pa b hb
  rw [latticeDist_comm]
  exact buffered_gate_gap wide miss b hb a pa.1

#print axioms regular_port_alternative
#print axioms regular_port_alternative_rev
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

