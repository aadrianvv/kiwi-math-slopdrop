import OAI.RepresentationTheory.UniversalSquare.Semigroup.SemigroupTensor
/-! An actual ordered column joining tableau, retaining the specific
label allocation rather than an existential arbitrary tableau. -/
namespace KiwiLean.S0047.Allocation
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.Saxl.FlagColumns

def appendLabels {n m:ℕ}(rs ss:List ℕ)(e:Fin n≃Fin rs.sum)(f:Fin m≃Fin ss.sum):
    Fin (n+m)≃Fin (rs++ss).sum :=
  finSumFinEquiv.symm.trans ((e.sumCongr f).trans (appendPositions rs ss).symm)

theorem positioned_append_exact {n m d:ℕ}(rs ss:List ℕ)
    (e:Fin n≃Fin rs.sum)(f:Fin m≃Fin ss.sum)(N:ℕ→Fin d→ℂ):
    positioned (rs++ss) (appendLabels rs ss e f) N =
      positionProduct finSumFinEquiv.symm (positioned rs e N) (positioned ss f N) :=by
  unfold positioned
  rw [blocks_append]
  funext w
  have hl : leftWord (appendPositions rs ss) (w ∘ (appendLabels rs ss e f).symm) =
      (leftWord finSumFinEquiv.symm w) ∘ e.symm := by
    funext i
    simp [leftWord,appendLabels]
  have hr : rightWord (appendPositions rs ss) (w ∘ (appendLabels rs ss e f).symm) =
      (rightWord finSumFinEquiv.symm w) ∘ f.symm := by
    funext i
    simp [rightWord,appendLabels]
  change blocks rs N _ * blocks ss N _ = _
  rw [hl,hr]
  rfl

theorem positioned_canonical {n D:ℕ}(α:YoungDiagram)
    (e:Fin n≃Fin α.transpose.rowLens.sum)(hD:α.colLen 0≤D):
    positioned α.transpose.rowLens e (standard D)=
      letterLift (Fin.castLE hD) (polytabloid (e.trans (columnTableau α))) :=by
  have h:=standard_placed (toYoung α) (fun _=>rfl) (fun _ _=>Iff.rfl) hD
  change blocks α.transpose.rowLens (standard D)=letterLift (Fin.castLE hD) (polytabloid (columnTableau α)) at h
  unfold positioned
  rw [h,relabelWord_letterLift,relabelWord_polytabloid,Equiv.symm_symm]

theorem canonical_tableau_positioned {n D:ℕ}{α:YoungDiagram}
    (a:Tableau n α)(hD:α.colLen 0≤D):
    positioned α.transpose.rowLens (a.trans (columnTableau α).symm) (standard D)=
       letterLift (Fin.castLE hD) (polytabloid a) :=by
  rw [positioned_canonical _ _ hD]
  have e:(a.trans (columnTableau α).symm).trans (columnTableau α)=a:=by
    apply Equiv.ext
    intro i
    exact (columnTableau α).apply_symm_apply (a i)
  rw [e]

#print axioms positioned_append_exact
#print axioms positioned_canonical
end
end KiwiLean.S0047.Allocation
