import KiwiLean.S0047.TabloidWords
import TauCeti.RepresentationTheory.Symmetric.RowColumnSubgroup

namespace KiwiLean.S0047
open OAI.Saxl TauCeti
noncomputable section

theorem word_eq_iff_rowIndex_eq {μ : YoungDiagram} {t u : YoungTableau μ} :
    rowWord t.symm = rowWord u.symm ↔ t.rowIndex = u.rowIndex := by
  constructor
  · intro h; funext i; exact congrArg Fin.val (congrFun h i)
  · intro h; funext i; exact Fin.ext (congrFun h i)

theorem word_relabel {μ : YoungDiagram} (t : YoungTableau μ) (g : Equiv.Perm (Fin μ.card)) :
    rowWord (t.relabel g).symm = rowWord t.symm ∘ g.symm := rfl

theorem columnGroup_symmetric_tableau {μ : YoungDiagram} (t : YoungTableau μ) :
    columnGroup t.symm = t.colSubgroup := by
  ext g
  exact YoungTableau.mem_colSubgroup.symm

/-- On the column alternating sum defining a rational polytabloid, the basis map is the
actual complex polytabloid, term by term and with the same sign convention. -/
theorem wordLinear_columnSum {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ)
    {Q : Type*} [MulAction (Equiv.Perm (Fin n)) Q] (w : Q → Fin n → Fin (μ.colLen 0))
    (hw : ∀ (g : Equiv.Perm (Fin n)) q, w (g • q) = w q ∘ g.symm)
    (q : Q) (hq : w q = rowWord t) :
    letI := Fintype.ofFinite (columnGroup t)
    tabloidWordLinear w (∑ g : columnGroup t,
       ((Equiv.Perm.sign (g : Equiv.Perm (Fin n)) : ℤ) : ℚ) •
         MonoidAlgebra.single ((g : Equiv.Perm (Fin n)) • q) (1 : ℚ)) = polytabloid t := by
  classical
  unfold polytabloid
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [map_smul, tabloidWordLinear_single, hw, hq, wordRep_single]
  simp only [Int.cast_smul_eq_zsmul]


#print axioms wordLinear_columnSum
end
end KiwiLean.S0047
