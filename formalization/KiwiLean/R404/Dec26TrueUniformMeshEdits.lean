import KiwiLean.R404.Dec26PhysicalEveryMeshEdit
import KiwiLean.R404.Dec26LinearInnerMultiple
import KiwiLean.R404.Dec26LinearAlignedBoardEdit
/-! Genuine common strain modulus for the original signed event under any
edits of all four room faces and all terminal endpoints. One modulus is
fixed before the mesh, the size of the edit, the rival rectangle, its
terminals and the colour. Shift widths can tend to infinity. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam
open KiwiLean.R398.Arm (critical)
open scoped Classical Topology
noncomputable section

theorem uniform_every_mesh_edit {D P Q:Rect}(dx:D.xlo<D.xhi)(dy:D.ylo<D.yhi)
    (vp:validRect P)(vq:validRect Q)(pin:P.inside D)(qin:Q.inside D)(off:Disjoint P.sites Q.sites)
    (aligned:∀δ:ℝ,0<δ → ∃A q:ℕ,0<A ∧ 0<q ∧ ∀ᶠ n:ℕ in atTop,∀e:ℕ,e*q≤n→
      ∀E:Rect,(Frame.scaleRect D (A*n)).inside E→ E.inside ((Frame.scaleRect D (A*n)).grow e)→
        (siteLaw critical).real (fixedPortsEdit D P Q E (A*n))<δ)
    (micro:∀w:ℕ,∀δ:ℝ,0<δ → ∃q:ℕ,0<q ∧ ∀ᶠ n:ℕ in atTop,∀e:ℕ,e*q≤n→
      boundedPortFee (siteLaw critical) (n*w) n e δ)
    {ε:ℝ}(ep:0<ε):
    ∃L:ℕ,0<L ∧ ∀n e:ℕ,(e+1)*L≤n→∀E X Y:Rect,nearEdges E (Frame.scaleRect D n) e →
      nearEdges X (Frame.scaleRect P n) e → nearEdges Y (Frame.scaleRect Q n) e →
      X.inside E → Y.inside E → validRect X → validRect Y → ∀b:Bool,
      (siteLaw critical).real (clash (Frame.scaleRect D n) (Frame.scaleRect P n) (Frame.scaleRect Q n)
        E X Y b)<ε:=by
  let δ:ℝ:=ε/7
  have dp:0<δ:=by dsimp only [δ];linarith
  obtain ⟨B,_,bounds⟩:=some_coord_bound D
  obtain ⟨A,r,ap,_,out⟩:=aligned δ dp
  obtain ⟨s,_,base⟩:=micro (4*B+2) δ dp
  obtain ⟨N0,old⟩:=eventually_atTop.mp out
  obtain ⟨N1,pay⟩:=eventually_atTop.mp base
  obtain ⟨L,lp,chart⟩:=affordable_inner_multiple A B (max N0 N1) (max r s) ap
  refine ⟨L,lp,?_⟩
  intro n e thin
  obtain ⟨q,a,eq,lo,hi,big,span,budget⟩:=chart n e thin
  subst n
  let W:=2*e+(2*e+A)*(2*B)
  have aq:q≤A*q:=Nat.le_mul_of_pos_left q ap
  have amax:a≤A*q:=hi.le.trans (span.trans aq)
  have wr:W*r≤q:=(Nat.mul_le_mul_left W (le_max_left ..)).trans budget
  have ws:W*s≤A*q:=((Nat.mul_le_mul_left W (le_max_right ..)).trans budget).trans aq
  have cash:=pay (A*q) (((le_max_right N0 N1).trans big).trans aq) W ws
  have ro:=old q ((le_max_left N0 N1).trans big) W wr
  let u:=lowerShift D a e
  let m:=A*q
  let G:=movedBoard (Frame.scaleRect D m) u
  let U:=movedBoard (Frame.scaleRect P m) u
  let V:=movedBoard (Frame.scaleRect Q m) u
  have width:2*e+a*(2*B)≤W:=Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_of_lt hi)) _
  have board (E:Rect)(bn:nearEdges E (Frame.scaleRect D (m+a)) e):
      G.inside E ∧ E.inside (G.grow (2*e+a*(2*B))):=common_inner_board D E B ⟨dx,dy⟩ bounds lo bn
  have port (P X:Rect)(pin:P.inside D)(v:validRect P)(near:nearEdges (Frame.scaleRect P (m+a)) X e):
      nearEdges (movedBoard (Frame.scaleRect P m) u) X (e+a*(2*B)+e):=
    near_edges_trans (same_shift_for_all_ports D P _ a e B bounds pin v) near
  have feeRoom (E X Y:Rect)(bn:nearEdges E (Frame.scaleRect D (m+a)) e)
      (pn:nearEdges X (Frame.scaleRect P (m+a)) e)(zn:nearEdges Y (Frame.scaleRect Q (m+a)) e)
      (px:X.inside E)(py:Y.inside E)(vx:validRect X)(vy:validRect Y):
      (siteLaw critical).real (clash G U V E X Y false)<3*δ:=by
    obtain ⟨wide,close⟩:=board E bn
    have edit:=(translated_room_fee (D:=Frame.scaleRect D m) (P:=Frame.scaleRect P m) (Q:=Frame.scaleRect Q m)
        (r:=W) (δ:=δ) (fun E l r=>ro E l r) u E wide (room_inside_trans close (rect_grow_mono _ width)))
    have oldp:=nested_source_ports (m:=m) u bounds vp vq pin qin off
    have finalp:=nested_target_ports bounds vp vq pin qin off px py vx vy pn zn lo amax
    have lim:e+a*(2*B)+e≤W:=by omega
    exact priced_single_bracket oldp finalp wide
      (near_edges_symm (near_edges_mono (port P X pin vp (near_edges_symm pn)) lim))
      (near_edges_symm (near_edges_mono (port Q Y qin vq (near_edges_symm zn)) lim))
      edit cash
  intro E X Y bn pn zn px qy vx vy b
  have first:=feeRoom (Frame.scaleRect D (m+a)) (Frame.scaleRect P (m+a)) (Frame.scaleRect Q (m+a))
     (near_edges_refl ..) (near_edges_refl ..) (near_edges_refl ..)
     (dilation_nested pin _) (dilation_nested qin _) (dilation_valid vp _) (dilation_valid vq _)
  have last:=feeRoom E X Y bn pn zn px qy vx vy
  have path:=clash_chain (siteLaw critical) (Frame.scaleRect D (m+a)) (Frame.scaleRect P (m+a))
       (Frame.scaleRect Q (m+a)) G U V E X Y false
  rw [clash_comm (Frame.scaleRect D (m+a)) (Frame.scaleRect P (m+a)) (Frame.scaleRect Q (m+a)) G U V false] at path
  have fin:(siteLaw critical).real (clash (Frame.scaleRect D (m+a)) (Frame.scaleRect P (m+a))
      (Frame.scaleRect Q (m+a)) E X Y false)<ε:=by
    dsimp only [δ] at first last
    linarith only [first,last,path,ep]
  cases b
  · exact fin
  exact (clash_both_colours ..).trans_lt fin


#print axioms uniform_every_mesh_edit
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

