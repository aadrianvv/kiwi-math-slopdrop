import KiwiLean.R404.Dec23RecordAxisLaws

/-! Physical crossing interfaces for the positive-record construction. -/
namespace KiwiLean.R404.Triangular
open Set Finset MeasureTheory Real RectPivotal
open KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators
noncomputable section

theorem StripWindow.literal_closed {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m l J k : ℕ}
    (H : StripWindow (unitInterval.symm p) q m) (hm : 1≤m) (hl : 20≤l) (hJ : 100≤J) (room : 22*l≤J*m)
    (i : ShieldClosedIndex) : q^(2*J+1)≤(siteLaw p).real (literalShieldClosedTest k l i).event := by
  exact RecordCross.literal_closed_strip_lower H hm (by omega) (by omega) (k:=k) (l:=l)
    ((by omega : 12*l ≤ 22*l).trans room) i

#print axioms StripWindow.literal_closed
end
end KiwiLean.R404.Triangular
