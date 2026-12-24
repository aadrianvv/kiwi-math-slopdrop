import KiwiLean.S0047.EnlargedTwistJoinPositions
import KiwiLean.S0047.EnlargedTwistJoinCanonical
/-! An actual physical split tableau joins polytabloids while preserving
which genuine source columns each block of labels occupies. -/
namespace KiwiLean.S0047.Allocation
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.Saxl.FlagColumns
variable {n m:ℕ} {α β γ:YoungDiagram}

def joinedTableau (a:Tableau n β)(b:Tableau m γ)
    (cols:β.transpose.rowLens++γ.transpose.rowLens=α.transpose.rowLens):Tableau (n+m) α :=
  ((appendLabels β.transpose.rowLens γ.transpose.rowLens
    (a.trans (columnTableau β).symm) (b.trans (columnTableau γ).symm)).trans
    (finCongr (congrArg List.sum cols))).trans (columnTableau α)

private theorem positioned_congr_lists {n d:ℕ}{rs ss:List ℕ}(cols:rs=ss)
    (e:Fin n≃Fin rs.sum)(N:ℕ→Fin d→ℂ):
    positioned ss (e.trans (finCongr (congrArg List.sum cols))) N=positioned rs e N:=by
  subst ss
  have E:e.trans (finCongr (congrArg List.sum (rfl:rs=rs)))=e:=by ext i;rfl
  rw [E]

private theorem enum_congr_lists {rs ss:List ℕ}(cols:rs=ss)(i:Fin rs.sum):
    col (enumerate ss (finCongr (congrArg List.sum cols) i))=col (enumerate rs i):=by
  subst ss;rfl

theorem joined_polytabloid {D:ℕ}(a:Tableau n β)(b:Tableau m γ)
    (cols:β.transpose.rowLens++γ.transpose.rowLens=α.transpose.rowLens)
    (hβ:β.colLen 0≤D)(hγ:γ.colLen 0≤D)(hα:α.colLen 0≤D):
    letterLift (Fin.castLE hα) (polytabloid (joinedTableau a b cols))=
      positionProduct finSumFinEquiv.symm (letterLift (Fin.castLE hβ) (polytabloid a))
        (letterLift (Fin.castLE hγ) (polytabloid b)) :=by
  rw [joinedTableau,←positioned_canonical _ _ hα,positioned_congr_lists cols,positioned_append_exact,
    canonical_tableau_positioned a hβ,canonical_tableau_positioned b hγ]

theorem joined_col_left (a:Tableau n β)(b:Tableau m γ)
    (cols:β.transpose.rowLens++γ.transpose.rowLens=α.transpose.rowLens)(i:Fin n):
    ((joinedTableau a b cols) (Fin.castAdd m i)).val.2<β.transpose.rowLens.length:=by
  let e:=a.trans (columnTableau β).symm
  let f:=b.trans (columnTableau γ).symm
  change col (enumerate α.transpose.rowLens
    (finCongr (congrArg List.sum cols) (appendLabels β.transpose.rowLens γ.transpose.rowLens e f (Fin.castAdd m i))))<_
  rw [enum_congr_lists cols]
  have E:appendLabels β.transpose.rowLens γ.transpose.rowLens e f (Fin.castAdd m i)=
      (appendPositions β.transpose.rowLens γ.transpose.rowLens).symm (Sum.inl (e i)):=by
    simp [appendLabels]
  rw [E,append_enum_left]
  exact enum_col_lt _ _

theorem joined_col_right (a:Tableau n β)(b:Tableau m γ)
    (cols:β.transpose.rowLens++γ.transpose.rowLens=α.transpose.rowLens)(j:Fin m):
    β.transpose.rowLens.length≤((joinedTableau a b cols) (Fin.natAdd n j)).val.2:=by
  let e:=a.trans (columnTableau β).symm
  let f:=b.trans (columnTableau γ).symm
  change _≤col (enumerate α.transpose.rowLens
    (finCongr (congrArg List.sum cols) (appendLabels β.transpose.rowLens γ.transpose.rowLens e f (Fin.natAdd n j))))
  rw [enum_congr_lists cols]
  have E:appendLabels β.transpose.rowLens γ.transpose.rowLens e f (Fin.natAdd n j)=
      (appendPositions β.transpose.rowLens γ.transpose.rowLens).symm (Sum.inr (f j)):=by
    simp [appendLabels]
  rw [E,append_enum_right];omega

theorem joined_col_left_eq (a:Tableau n β)(b:Tableau m γ)
    (cols:β.transpose.rowLens++γ.transpose.rowLens=α.transpose.rowLens)(i:Fin n):
    ((joinedTableau a b cols) (Fin.castAdd m i)).val.2=(a i).val.2:=by
  let e:=a.trans (columnTableau β).symm
  let f:=b.trans (columnTableau γ).symm
  change col (enumerate α.transpose.rowLens
    (finCongr (congrArg List.sum cols) (appendLabels β.transpose.rowLens γ.transpose.rowLens e f (Fin.castAdd m i))))=_
  rw [enum_congr_lists cols]
  have E:appendLabels β.transpose.rowLens γ.transpose.rowLens e f (Fin.castAdd m i)=
      (appendPositions β.transpose.rowLens γ.transpose.rowLens).symm (Sum.inl (e i)):=by
    simp [appendLabels]
  rw [E,append_enum_left]
  change ((columnTableau β) (e i)).val.2=(a i).val.2
  exact congrArg (fun z:β.cells=>z.val.2) ((columnTableau β).apply_symm_apply (a i))

#print axioms joined_col_left_eq
#print axioms joined_polytabloid
#print axioms joined_col_left
#print axioms joined_col_right
end
end KiwiLean.S0047.Allocation
