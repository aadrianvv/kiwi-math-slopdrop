import KiwiLean.R404.Dec26OrdinaryFreshForest

/-! Exact conditional factorization across different, adaptively discovered
interiors of the microscopic boundary exploration.  The previously exposed
part may include all reached sets from every boundary subwire.  Internal
events in one child may be arbitrarily correlated with one another. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.FreshForest
open Set MeasureTheory Function
open scoped Classical BigOperators
variable {I:Type*} [Fintype I]

theorem fresh_branch_product (p:Icc (0:ℝ) 1) (V W F:Set Site) (fin:V.Finite)
    (pass:(Set Site → Set Site) → Prop)(x:I→Site)
    (separate:∀ i j,i≠j→¬Walk (unseen V F) (x i) (x j))
    (E:I→Set Config)(read:∀i,ReadsColors (pocket V F (x i)) (E i)):
    (siteLaw p).real (outsideCell V W F pass ∩ ⋂i,E i)=
      (siteLaw p).real (outsideCell V W F pass) * ∏ i,(siteLaw p).real (E i) := by
  let D : Option I → Set Site := fun i=>i.elim (V \ unseen V F) (fun j=>pocket V F (x j))
  let T : Option I → Set Config := fun i=>i.elim (outsideCell V W F pass) E
  have dis (i:I) : Disjoint (V \ unseen V F) (pocket V F (x i)) :=
    Set.disjoint_left.mpr fun _ l r=>l.2 (pocket_subset _ _ _ r)
  have pd : Pairwise (Disjoint on D) := by
    intro i j ne
    cases i <;> cases j
    · exact (ne rfl).elim
    · exact dis _
    · exact (dis _).symm
    · rename_i i j
      exact pocket_disjoint (separate i j (fun eq=>ne (congrArg some eq)))
  have df (i:Option I) : (D i).Finite := by
    cases i with
    | none=>exact fin.subset sdiff_subset
    | some j=>exact fin.subset (fun _ m=>(pocket_subset _ _ _ m).1)
  have rt (i:Option I):ReadsColors (D i) (T i) := by
    cases i with
    | none=>exact cell_reads V W F pass
    | some j=>exact read j
  have h:=siteLaw_iInter_eq_prod_of_disjoint_support p D pd df T rt
  simpa only [Set.iInter_option,Fintype.prod_option,T,Option.elim_none,Option.elim_some] using h

/-- This normalization costs nothing even for a cell whose probability tends
to zero with the mesh: independence here is an identity, not weak mixing. -/
theorem conditional_branch_product (p:Icc (0:ℝ) 1) (V W F:Set Site) (fin:V.Finite)
    (pass:(Set Site → Set Site) → Prop)(pay:0<(siteLaw p).real (outsideCell V W F pass))(x:I→Site)
    (separate:∀ i j,i≠j→¬Walk (unseen V F) (x i) (x j))
    (E:I→Set Config)(read:∀i,ReadsColors (pocket V F (x i)) (E i)):
    (siteLaw p).real (outsideCell V W F pass ∩ ⋂i,E i) /
      (siteLaw p).real (outsideCell V W F pass) = ∏ i,(siteLaw p).real (E i) := by
  rw [fresh_branch_product p V W F fin pass x separate E read]
  field_simp [ne_of_gt pay]

#print axioms fresh_branch_product
#print axioms conditional_branch_product
end KiwiLean.R404.Triangular.GPSPlane.FreshForest
end


