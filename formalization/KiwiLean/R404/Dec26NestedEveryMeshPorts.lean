import KiwiLean.R404.Dec26NestedIntegerBracket
/-! The common inner chart also gives actual admissible *both*
terminal comparisons, including a one-point boundary port. The same
offset works simultaneously for the board and any interior/on-wall
rectangles; no recentering per random event. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

theorem near_edges_trans {P Q W:Rect}{e f:ℕ}(a:nearEdges P Q e)(b:nearEdges Q W f):
    nearEdges P W (e+f):=by
  dsimp only [nearEdges,Rect.inside,Rect.grow] at a b ⊢
  push_cast
  omega

private theorem close_chart_coordinate {x l h:ℤ}{m a e B:ℕ}(low:-(B:ℤ)≤l)(hi:h≤B)
    (lo:l≤x)(up:x≤h):
    let new:=x*(m:ℤ)+(l*(a:ℤ)+e); let orig:=x*(m+a:ℕ)
    let w:=((e+a*(2*B):ℕ):ℤ)
    new-w≤orig ∧ orig-w≤new ∧ new≤orig+w ∧ orig≤new+w:=by
  dsimp only
  have a0:=Int.natCast_nonneg a
  have e0:=Int.natCast_nonneg e
  have range:=mul_nonneg a0 (show (0:ℤ)≤x-l by omega)
  have cut:(a:ℤ)*(x-l)≤a*(2*B):=mul_le_mul_of_nonneg_left (by omega) a0
  have W:=mul_nonneg a0 (show (0:ℤ)≤2*B by have z:=Int.natCast_nonneg B;omega)
  push_cast
  constructor
  · nlinarith only [range,W]
  constructor
  · nlinarith only [cut,e0]
  constructor
  · nlinarith only [range,W]
  nlinarith only [cut,e0]

theorem same_shift_for_all_ports (D P:Rect)(m a e B:ℕ)(span:coordBound D B)
    (pin:P.inside D)(ok:P.xlo≤P.xhi ∧ P.ylo≤P.yhi):
    nearEdges (movedBoard (Frame.scaleRect P m) (lowerShift D a e))
      (Frame.scaleRect P (m+a)) (e+a*(2*B)):=by
  have l:=close_chart_coordinate (m:=m) (a:=a) (e:=e) span.1 span.2.1 pin.1 (ok.1.trans pin.2.1)
  have r:=close_chart_coordinate (m:=m) (a:=a) (e:=e) span.1 span.2.1 (pin.1.trans ok.1) pin.2.1
  have b:=close_chart_coordinate (m:=m) (a:=a) (e:=e) span.2.2.1 span.2.2.2 pin.2.2.1 (ok.2.trans pin.2.2.2)
  have t:=close_chart_coordinate (m:=m) (a:=a) (e:=e) span.2.2.1 span.2.2.2 (pin.2.2.1.trans ok.2) pin.2.2.2
  exact ⟨⟨l.2.1,r.2.2.1,b.2.1,t.2.2.1⟩,l.1,r.2.2.2,b.1,t.2.2.2⟩

theorem common_board_and_ports_at_every_mesh (D:Rect)(B K e n:ℕ)(kp:0<K)(en:2*e≤n)
    (pos:D.xlo<D.xhi ∧ D.ylo<D.yhi)(span:coordBound D B):
    ∃m a:ℕ,n=K*m+a ∧ 2*e≤a ∧ a<2*e+K ∧
      (∀E:Rect,nearEdges E (Frame.scaleRect D n) e →
        let G:=movedBoard (Frame.scaleRect D (K*m)) (lowerShift D a e)
        G.inside E ∧ E.inside (G.grow (2*e+a*(2*B)))) ∧
      ∀P P':Rect,P.inside D → P.xlo≤P.xhi ∧ P.ylo≤P.yhi →
        nearEdges (Frame.scaleRect P n) P' e →
        nearEdges (movedBoard (Frame.scaleRect P (K*m)) (lowerShift D a e)) P' (e+a*(2*B)+e):=by
  obtain ⟨m,a,eq,low,hi⟩:=located_multiple K e n kp en
  subst n
  exact ⟨m,a,rfl,low,hi,fun E near=>common_inner_board D E B pos span low near,
    fun P P' pin vp near=>near_edges_trans (same_shift_for_all_ports D P _ a e B span pin vp) near⟩

#print axioms common_board_and_ports_at_every_mesh
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
