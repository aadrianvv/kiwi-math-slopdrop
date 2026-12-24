import KiwiLean.S0047.EnlargedWideGap
import KiwiLean.S0047.RankedReduction

/-! An actual optimal triangular source gives *every* required wide-gap target,
including the critical-width hooks and the two-row boundary. Only the short
arms are removed. No assumption of target-transpose invariance is made. -/
namespace KiwiLean.S0047.Shape
open OAI.Saxl
noncomputable section

theorem wide_of_optimal {m b s:ℕ} (hm:4≤m) (hs:1≤s)
    (stair:OptimalSplitSource (stairTableau m)) (rp:0<2*b+s-1) (μ:YoungDiagram)
    (deg:μ.card=(enlarged m b s hm hs).card)
    (room:μ.rowLen 1+2*(2*b+s-1)≤μ.rowLen 0)
    (wide:2+2*(2*b+s-1)≤μ.rowLen 0) (nonexceptional:0<μ.rowLen 2 ∨ 3≤μ.rowLen 1) :
    Both (enlarged m b s hm hs) μ :=by
  let k:=2*(2*b+s-1)
  let τ:=removeSingletons μ k
  have E:hAdd τ (rect 1 k)=μ:=restore_singletons room
  have sz:τ.card=(staircase m).card:=by
    have H:=congrArg YoungDiagram.card E
    rw [hAdd_card,rect_card,one_mul] at H
    rw [enlarged_card] at deg
    dsimp [k] at H;omega
  have row (i:ℕ):μ.rowLen i=τ.rowLen i+(if i<1 then k else 0):=by
    have H:=congrArg (fun t:YoungDiagram=>t.rowLen i) E
    simpa only [hAdd_row,rect_row] using H.symm
  have A:μ.rowLen 0=τ.rowLen 0+k:=by simpa using row 0
  have B:μ.rowLen 1=τ.rowLen 1:=by simpa using row 1
  have C:μ.rowLen 2=τ.rowLen 2:=by simpa using row 2
  have req:ExteriorRequired τ:=by
    have big:2≤τ.rowLen 0:=by dsimp [k] at A;omega
    rcases nonexceptional with H|H
    · have h:2<τ.colLen 0:=YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega:0<τ.rowLen 2))
      exact ⟨by omega,by omega,by omega⟩
    · have h:1<τ.colLen 0:=YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega:0<τ.rowLen 1))
      exact ⟨by omega,by omega,by omega⟩
  let t:=canonicalTableau τ sz
  obtain ⟨plus,minus⟩:=stair.double_required τ t req
  apply enlarged_of_gap_residual hm hs rp μ room
  intro p
  apply Occurs.from_one (stairTableau m) t
  cases p with
  | false=>exact minus
  | true=>exact plus

#print axioms wide_of_optimal
end
end KiwiLean.S0047.Shape
