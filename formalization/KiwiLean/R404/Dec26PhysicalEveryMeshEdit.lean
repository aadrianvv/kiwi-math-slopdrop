import KiwiLean.R404.Dec26NestedFeePorts
/-! An actual room and both *moving* ports compared on the same
field with a translated, arithmetically aligned inner source.
Only the two real aperture fees of those same ports are charged. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam
open KiwiLean.R398.Arm (critical)
open scoped Classical Topology
noncomputable section

theorem near_edges_symm {A B:Rect}{r:ℕ}(ab:nearEdges A B r):nearEdges B A r:=⟨ab.2,ab.1⟩

theorem dilation_nested {D P:Rect}(h:P.inside D)(n:ℕ):
    (Frame.scaleRect P n).inside (Frame.scaleRect D n):=by
  obtain ⟨x,y,z,t⟩:=h
  exact ⟨mul_le_mul_of_nonneg_right x (Int.natCast_nonneg n),
    mul_le_mul_of_nonneg_right y (Int.natCast_nonneg n),mul_le_mul_of_nonneg_right z (Int.natCast_nonneg n),
    mul_le_mul_of_nonneg_right t (Int.natCast_nonneg n)⟩

theorem dilation_valid {P:Rect}(h:validRect P)(n:ℕ):validRect (Frame.scaleRect P n):=
  ⟨mul_le_mul_of_nonneg_right h.1 (Int.natCast_nonneg n),mul_le_mul_of_nonneg_right h.2 (Int.natCast_nonneg n)⟩

theorem priced_single_bracket {G P Q E X Y:Rect}{m w e:ℕ}{δ:ℝ}(src:FeePorts G P Q m w)
    (dst:FeePorts E X Y m w)(inside:G.inside E)
    (nearP:nearEdges X P e)(nearQ:nearEdges Y Q e)
    (edit:(siteLaw critical).real (clash G P Q E P Q false)<δ)
    (fee:boundedPortFee (siteLaw critical) w m e δ):
    (siteLaw critical).real (clash G P Q E X Y false)<3*δ:=by
  have ports: (siteLaw critical).real (clash E P Q E X Y false)≤
      (siteLaw critical).real (SingleMove.charge E P Q e)+(siteLaw critical).real (SingleMove.charge E X Y e):=
    (measureReal_mono (port_edits_one_field nearP nearQ false)).trans (measureReal_union_le ..)
  have old:=(src.larger inside).cost fee
  have newFee:=dst.cost fee
  have tri:=clash_chain (siteLaw critical) G P Q E P Q E X Y false
  linarith only [tri,ports,edit,old,newFee]

theorem same_mesh_edit_of_aligned {D P Q:Rect}(dx:D.xlo<D.xhi)(dy:D.ylo<D.yhi)
    (vp:validRect P)(vq:validRect Q)(pin:P.inside D)(qin:Q.inside D)(off:Disjoint P.sites Q.sites)
    (aligned:∀δ:ℝ,0<δ → ∃A:ℕ,0<A ∧ ∀e:ℕ,∀ᶠ n:ℕ in atTop,∀B:Rect,(Frame.scaleRect D (A*n)).inside B →
      B.inside ((Frame.scaleRect D (A*n)).grow e) → (siteLaw critical).real (fixedPortsEdit D P Q B (A*n))<δ)
    (micro:∀w e:ℕ,∀δ:ℝ,0<δ → ∀ᶠ n:ℕ in atTop,boundedPortFee (siteLaw critical) (n*w) n e δ)
    (e:ℕ){ε:ℝ}(ep:0<ε):
    ∀ᶠ n:ℕ in atTop,∀E X Y:Rect,nearEdges E (Frame.scaleRect D n) e →
      nearEdges X (Frame.scaleRect P n) e → nearEdges Y (Frame.scaleRect Q n) e →
      X.inside E → Y.inside E → validRect X → validRect Y → ∀b:Bool,
      (siteLaw critical).real (clash (Frame.scaleRect D n) (Frame.scaleRect P n) (Frame.scaleRect Q n)
        E X Y b)<ε:=by
  let δ:ℝ:=ε/7
  have dp:0<δ:=by dsimp only [δ];linarith
  obtain ⟨B,_,bounds⟩:=some_coord_bound D
  obtain ⟨A,ap,run⟩:=aligned δ dp
  let upper:=2*e+A
  let W:=2*e+upper*(2*B)
  obtain ⟨N0,old⟩:=eventually_atTop.mp (run W)
  obtain ⟨N1,pay⟩:=eventually_atTop.mp (micro (4*B+2) W δ dp)
  let N:=max upper (max N0 N1)
  filter_upwards [eventually_ge_atTop (A*N+upper)] with n big
  have env:2*e≤n:=by dsimp only [upper] at big;omega
  obtain ⟨q,a,eq,lo,hi,board,port⟩:=common_board_and_ports_at_every_mesh D B A e n ap env ⟨dx,dy⟩ bounds
  subst n
  have qn:N≤q:=by
    by_contra! less
    have le:=Nat.mul_le_mul_left A less.le
    change a<upper at hi
    omega
  have largeQ:q≤A*q:=by
    calc q=1*q:=(Nat.one_mul q).symm
         _≤A*q:=Nat.mul_le_mul_right q ap
  have amax:a≤A*q:=by
    have z:upper≤N:=le_max_left .. 
    change a<upper at hi
    omega
  have cash:=pay (A*q) (le_trans ((le_max_right N0 N1).trans (le_max_right upper _)) (qn.trans largeQ))
  have ro:=old q ((le_max_left N0 N1).trans ((le_max_right upper _).trans qn))
  let u:=lowerShift D a e
  let m:=A*q
  let G:=movedBoard (Frame.scaleRect D m) u
  let U:=movedBoard (Frame.scaleRect P m) u
  let V:=movedBoard (Frame.scaleRect Q m) u
  have width:2*e+a*(2*B)≤W:=Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_of_lt hi)) _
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

#print axioms priced_single_bracket
#print axioms same_mesh_edit_of_aligned
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

