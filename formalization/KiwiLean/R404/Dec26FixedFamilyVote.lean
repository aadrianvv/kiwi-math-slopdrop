import KiwiLean.R404.Dec26RealFamilyLayout
import KiwiLean.R404.Dec26SamePositiveProgramme
/-! Specialization to the explicit, bounded half-grid family. The
positive programme and EVERY rectangle read in it are fixed before
sampling or magnifying. No limiting continuous graph is assumed. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam GPSPlane.Cutoff.Moment.Corridor
open scoped Classical Topology
noncomputable section

abbrev RealAtom (D P Q:Rect)(B f t:ℕ):=Atom (familyIndex D P Q B f t) (8*t^9+1)
def fixedFamilyEvent (D P Q:Rect)(B f t n:ℕ)(v:RealAtom D P Q B f t):Set Config:=
  atomEvent (Frame.scaleRect D (baseMag f t)) (realCenter D P Q B f t) (2*t^9) 1 n v
def fixedFamilyVote (D P Q:Rect)(B f t n:ℕ)(ω:Config):Prop:=
  let s:=baseMag f t
  readProgram (N:=8*t^9+1) (Frame.scaleRect D s) (Frame.scaleRect P s) (Frame.scaleRect Q s)
    (realCenter D P Q B f t) (2*t^9) 1 (t^8-1) (16*t^9+1+t^8)
    (realTip D P f t) (realTip D Q f t) (fun v=>ω∈fixedFamilyEvent D P Q B f t n v)

theorem base_family_anchors (D P Q:Rect)(B f:ℕ){t:ℕ}(tp:2≤t):
    let c:=realCenter D P Q B f t; let x:=realTip D P f t; let y:=realTip D Q f t; let d:=2*t^9
    (∀j,x∉(Rect.box (c j) (2*d)).sites ∧ y∉(Rect.box (c j) (2*d)).sites) ∧
    ∀i:Port (familyIndex D P Q B f t) (8*t^9+1),
     x∉(Rect.box (vertexCenter c d 1 i) (t^8)).sites ∧ y∉(Rect.box (vertexCenter c d 1 i) (t^8)).sites:=by
  dsimp only
  have clear (j:familyIndex D P Q B f t):
      3*(2*t^9)<latticeDist (realCenter D P Q B f t j) (realTip D P f t) ∧
      3*(2*t^9)<latticeDist (realCenter D P Q B f t j) (realTip D Q f t):=half_tip_clear j
  have bound (j:Fin (8*t^9+1)):j.val*1≤4*(2*t^9):=by have :=j.isLt;omega
  have h:t^8≤2*t^9:=by
    calc t^8≤t^8*t:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (t^8) (show 1≤t by omega)
         _=t^9:=by ring
         _≤2*t^9:=by omega
  exact ⟨anchors_not_in_charts _ _ _ clear,anchors_not_in_gates _ _ _ clear bound h⟩

theorem actual_family_vote (D P Q:Rect)(B f:ℕ){t n:ℕ}(tp:2≤t)(np:0<n)(ω:Config):
    let s:=baseMag f t;let c:=realCenter D P Q B f t;let m:=t^9;let h:=n*t^8-1
    readProgram (N:=8*m+1) (Frame.scaleRect (Frame.scaleRect D s) n)
      (Frame.scaleRect (Frame.scaleRect P s) n) (Frame.scaleRect (Frame.scaleRect Q s) n)
      (fun j=>magnify n (c j)) (2*(n*m)) n h (midWidth (16*(n*m)) n h)
      (magnify n (realTip D P f t)) (magnify n (realTip D Q f t))
      (observed (Frame.scaleRect (Frame.scaleRect D s) n) (fun j=>magnify n (c j)) (2*(n*m)) n ω) ↔
      fixedFamilyVote D P Q B f t n ω:=by
  dsimp only
  let c:=realCenter D P Q B f t
  let s:=baseMag f t
  have hp:0<t^8:=pow_pos (by omega:0<t) _
  have kp:0<n*t^8:=Nat.mul_pos np hp
  have dd:2*(n*t^9)=n*(2*t^9):=by ring
  have mid:midWidth (16*(n*t^9)) n (n*t^8-1)=n*(16*t^9+1+t^8):=by
    rw [midWidth,show n*t^8-1+1=n*t^8 by omega];ring
  obtain ⟨rooms,gates⟩:=base_family_anchors D P Q B f tp
  let reads:=observed (N:=8*t^9+1) (Frame.scaleRect (Frame.scaleRect D s) n)
    (fun j=>magnify n (c j)) (n*(2*t^9)) n ω
  have transfer:=fixed_read_program (Frame.scaleRect D s) (Frame.scaleRect P s) (Frame.scaleRect Q s)
    c (2*t^9) 1 (t^8) (16*t^9+1+t^8) (realTip D P f t) (realTip D Q f t) np hp rooms gates reads
  have price:reads=(fun e:RealAtom D P Q B f t=>ω∈fixedFamilyEvent D P Q B f t n e):=by
    funext e
    simpa only [reads,fixedFamilyEvent,Nat.mul_one,c,s] using
      propext (atom_observed (Frame.scaleRect D s) c (2*t^9) 1 n e ω)
  rw [dd,mid]
  simp only [Nat.mul_one] at transfer
  refine transfer.trans ?_
  unfold fixedFamilyVote
  rw [price]

#print axioms actual_family_vote
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
