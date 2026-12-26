import KiwiLean.R404.TriangularDifferentialWinding
import KiwiLean.R404.Dec25CorridorSlitRectangles
/-! In every rectangular room missing the two prescribed tips, the
integer open-path differential winding is the difference of EXPLICIT
endpoint potentials. Splitting any seam interval at the two tip rows
makes its weight fixed. Interior wiggles need no winding observable. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set GPSPlane.Cutoff.Moment.Seam LatticeWalkGraph
open scoped Classical
noncomputable section

def roomPhase (D:Rect)(tip z:Site):ℤ :=
  if D.xhi≤tip.1 then DartLoop.mark (tip.2<z.2) else 0

def twoPhase (D:Rect)(x y z:Site):ℤ :=roomPhase D x z-roomPhase D y z

theorem scan_in_cut_room {a b:Site}(p:latticeWalkGraph.Walk a b)(D:Rect)(tip:Site)
    (miss:tip∉D.sites)(inside:∀z∈p.support,z∈D.sites):
    scan p tip.1 tip.2=roomPhase D tip b-roomPhase D tip a:=by
  by_cases left:D.xhi≤tip.1
  · rw [roomPhase,roomPhase,ite_eq_left left,ite_eq_left left]
    exact scan_of_left p (fun z hz=>(inside z hz).2.1.trans left)
  simp only [roomPhase,ite_eq_right left,sub_self]
  by_cases right:tip.1<D.xlo
  · exact scan_of_right p (fun z hz=>right.trans_le (inside z hz).1)
  by_cases below:D.yhi≤tip.2
  · exact scan_of_below p (fun z hz=>(inside z hz).2.2.2.trans below)
  have above:tip.2<D.ylo:=by
    by_contra v
    exact miss ⟨le_of_not_gt right,le_of_lt (lt_of_not_ge left),le_of_not_gt v,
      le_of_lt (lt_of_not_ge below)⟩
  exact scan_of_above p (fun z hz=>above.trans_le (inside z hz).2.2.1)

theorem signed_room_weight {a b:Site}(p:latticeWalkGraph.Walk a b)(D:Rect)(x y:Site)
    (mx:x∉D.sites)(my:y∉D.sites)(inside:∀z∈p.support,z∈D.sites):
    differenceScan p x y = twoPhase D x y b-twoPhase D x y a:=by
  rw [differenceScan,scan_in_cut_room p D x mx inside,scan_in_cut_room p D y my inside]
  unfold twoPhase
  omega

theorem phase_on_seam (D:Rect)(tip:Site){P:Set Site}
    (cut:(∀z∈P,z.2≤tip.2) ∨ (∀z∈P,tip.2<z.2)) {a b:Site}(ha:a∈P)(hb:b∈P):
    roomPhase D tip a=roomPhase D tip b:=by
  unfold roomPhase
  by_cases left:D.xhi≤tip.1
  · simp only [left,ite_true]
    rcases cut with low|high
    · simp [DartLoop.mark,not_lt.mpr (low a ha),not_lt.mpr (low b hb)]
    simp [DartLoop.mark,high a ha,high b hb]
  simp [left]

theorem signed_room_port_weight {a b A B:Site}(p:latticeWalkGraph.Walk a b)(D:Rect)(x y:Site)
    (mx:x∉D.sites)(my:y∉D.sites)(inside:∀z∈p.support,z∈D.sites)
    {P Q:Set Site}(pa:a∈P)(qv:b∈Q)(pA:A∈P)(qB:B∈Q)
    (pc:∀tip∈({x,y}:Set Site),(∀z∈P,z.2≤tip.2) ∨ (∀z∈P,tip.2<z.2))
    (qc:∀tip∈({x,y}:Set Site),(∀z∈Q,z.2≤tip.2) ∨ (∀z∈Q,tip.2<z.2)):
    differenceScan p x y=twoPhase D x y B-twoPhase D x y A:=by
  rw [signed_room_weight p D x y mx my inside]
  simp only [twoPhase]
  rw [phase_on_seam D x (qc x (by simp)) qv qB,phase_on_seam D y (qc y (by simp)) qv qB,
      phase_on_seam D x (pc x (by simp)) pa pA,phase_on_seam D y (pc y (by simp)) pa pA]

#print axioms signed_room_port_weight
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
