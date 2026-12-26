import KiwiLean.R404.Dec26OrdinaryInterfacePower

/-! The many-passages event is an ordinary finite colour cylinder.
Stopping each interface at its first red-side exit of the outer box
keeps both incident faces in the same one-layer enlarged board. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open Set MeasureTheory

theorem colors_touch (e:Step):rightSite e=leftSite e ∨ adjacent (rightSite e) (leftSite e) := by
  have E:=out_faces (first e) e.1.2
  rw [outEdge_first] at E
  simpa only [E.1,E.2] using corner_contact (first e) (rightIndex e.1.2) (leftIndex e.1.2)

theorem one_more_face {c:Site}{b:ℕ}{e:Step}(hit:rightSite e∈boxAround c b):
    leftSite e∈boxAround c (b+1):=by
  change latticeDist c _ ≤ b+1
  rcases colors_touch e with eq|adj
  · rw [←eq];exact hit.trans (Nat.le_succ _)
  · exact (latticeDist_triangle c (rightSite e) (leftSite e)).trans
      (Nat.add_le_add hit (adjacent_latticeDist_le_one adj))

theorem lives_on_two_layers {w v:Config}{c:Site}{r b:ℕ}(hr:r≤b)(P:Excursion w c r b)
    (agree:Set.EqOn w v (boxAround c (b+1+1))):
    ∃Q:Excursion v c r b,Q.len≤P.len ∧ Q.edge=P.edge:=by
  have far:rightSite (P.edge P.stop)∉boxAround c b:=by
    change ¬latticeDist c (rightSite (P.edge P.stop))≤b
    rw [P.stop_radius hr];omega
  have col:∀j≤P.stop,oriented v (P.edge j):=by
    intro j bj
    have H:=P.board_mem hr j
    rw [show P.idx j=j from min_eq_left bj] at H
    have left:=agree (one_more_face H)
    have right:=agree (show rightSite (P.edge j)∈boxAround c (b+1+1) from H.trans (Nat.le_succ _))
    exact ⟨left.symm.trans (P.colored j (bj.trans P.stop_le)).1,right.symm.trans (P.colored j (bj.trans P.stop_le)).2⟩
  exact ⟨⟨P.stop,P.edge,col,(fun j hj=>P.joins j (hj.trans_le P.stop_le)),P.beginAt,far⟩,P.stop_le,rfl⟩

theorem manyTraversals_reads (n:ℕ)(c:Site)(r b:ℕ)(hr:r≤b):
    ReadsColors (boxAround c (b+1+1)) (manyTraversals n c r b):=by
  have imp (w v:Config)(same:Set.EqOn w v (boxAround c (b+1+1))):
      w∈manyTraversals n c r b → v∈manyTraversals n c r b:=by
    rintro ⟨P,dis⟩
    choose Q len eq using fun i=>lives_on_two_layers hr (P i) same
    refine ⟨Q,?_⟩
    intro i j u t ub tb hit
    exact dis i j _ _ (ub.trans (len _)) (tb.trans (len _))
      ((congrFun (eq i).symm u).trans (hit.trans (congrFun (eq j) t)))
  intro w v eqn
  exact ⟨imp w v eqn,imp v w eqn.symm⟩

theorem manyTraversals_measurable (n:ℕ)(c:Site)(r b:ℕ)(hr:r≤b):MeasurableSet (manyTraversals n c r b):=
  (manyTraversals_reads n c r b hr).measurableSet (finite_boxAround _ _)

#print axioms manyTraversals_measurable
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface
end

