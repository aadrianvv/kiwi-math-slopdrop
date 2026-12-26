import KiwiLean.R404.Dec26PhysicalShiftClash
import KiwiLean.R404.Dec26TrueAlignedBoardEdit

/-! Translate a genuine joint board edit, or edit two sharp terminals on
the very same room. No independent colour/crossing laws are invoked. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam
open KiwiLean.R398.Arm (critical)
open scoped Classical Topology
noncomputable section

theorem moved_back (D:Rect)(u:Site):movedBoard (movedBoard D (-u)) u=D:=by
  cases D
  simp only [movedBoard,Prod.fst_neg,Prod.snd_neg,neg_add_cancel_right]

theorem back_room {D E:Rect}{u:Site}{r:ℕ}(lo:(movedBoard D u).inside E)
    (hi:E.inside ((movedBoard D u).grow r)):
    D.inside (movedBoard E (-u)) ∧ (movedBoard E (-u)).inside (D.grow r):=by
  dsimp only [Rect.inside,Rect.grow,movedBoard,Prod.fst_neg,Prod.snd_neg] at lo hi ⊢
  omega

theorem translated_room_fee {D P Q:Rect}{r:ℕ}{δ:ℝ}
    (fee:∀E:Rect,D.inside E→ E.inside (D.grow r)→(siteLaw critical).real (clash D P Q E P Q false)<δ)
    (u:Site)(E:Rect)(lo:(movedBoard D u).inside E)(hi:E.inside ((movedBoard D u).grow r)):
    (siteLaw critical).real (clash (movedBoard D u) (movedBoard P u) (movedBoard Q u)
       E (movedBoard P u) (movedBoard Q u) false)<δ:=by
  obtain ⟨inc,close⟩:=back_room lo hi
  have eq:=clash_shift_price D P Q (movedBoard E (-u)) P Q u false
  rw [moved_back] at eq
  exact eq.trans_lt (fee _ inc close)

theorem port_edits_one_field {D P Q U V:Rect}{r:ℕ}(nearP:nearEdges U P r)(nearQ:nearEdges V Q r)(b:Bool):
    clash D P Q D U V b⊆SingleMove.charge D P Q r∪SingleMove.charge D U V r:=by
  intro ω h
  by_contra outside
  apply h
  constructor
  · exact SingleMove.enlarge_both_terminals Subset.rfl (Rect.inside_sub nearP.2) (Rect.inside_sub nearQ.2)
      (fun z=>outside (Or.inr z))
  exact SingleMove.enlarge_both_terminals Subset.rfl (Rect.inside_sub nearP.1) (Rect.inside_sub nearQ.1)
     (fun z=>outside (Or.inl z))

theorem clash_chain (μ:Measure Config)[IsFiniteMeasure μ](D P Q E A B G X Y:Rect)(b:Bool):
    μ.real (clash D P Q G X Y b)≤μ.real (clash D P Q E A B b)+μ.real (clash E A B G X Y b):=by
  apply (measureReal_mono (s₂:=clash D P Q E A B b∪clash E A B G X Y b) _).trans (measureReal_union_le ..)
  intro ω no
  by_contra outside
  exact no ((not_not.mp (fun h=>outside (Or.inl h))).trans (not_not.mp (fun h=>outside (Or.inr h))))

theorem clash_comm (D P Q E A B:Rect)(b:Bool):clash D P Q E A B b=clash E A B D P Q b:=by
  ext ω
  exact not_congr iff_comm

#print axioms translated_room_fee
#print axioms port_edits_one_field
#print axioms clash_chain
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

