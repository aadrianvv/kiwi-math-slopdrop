import OAI.RepresentationTheory.UniversalSquare.Semigroup.SemigroupTensor

/-! Ordered actual positions in an appended list of source columns.
These lemmas track the source *columns* of every attached label. -/
namespace KiwiLean.S0047.Allocation
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.Saxl.FlagColumns

theorem append_enum_left (rs ss:List ℕ)(i:Fin rs.sum):
    col (enumerate (rs++ss) ((appendPositions rs ss).symm (Sum.inl i))) =
      col (enumerate rs i) :=by
  induction rs with
  | nil=>exact Fin.elim0 i
  | cons r rs ih=>
    obtain ⟨j,rfl⟩:=finSumFinEquiv.surjective i
    rcases j with j|j
    · have h:((appendPositions (r::rs) ss).symm (Sum.inl (finSumFinEquiv (Sum.inl j))))=
          Fin.castAdd (rs++ss).sum j:=by
        apply Fin.ext
        rfl
      rw [h]
      change col (enumerate (r::(rs++ss)) (Fin.castAdd (rs++ss).sum j))=
        col (enumerate (r::rs) (Fin.castAdd rs.sum j))
      rw [enumerate_left,enumerate_left]
      rfl
    · have h:((appendPositions (r::rs) ss).symm (Sum.inl (finSumFinEquiv (Sum.inr j))))=
          Fin.natAdd r ((appendPositions rs ss).symm (Sum.inl j)):=by
        apply Fin.ext
        rfl
      rw [h]
      change col (enumerate (r::(rs++ss)) (Fin.natAdd r ((appendPositions rs ss).symm (Sum.inl j))))=
        col (enumerate (r::rs) (Fin.natAdd r j))
      have L := congrArg (@col (r::(rs++ss))) (enumerate_right r (rs++ss) ((appendPositions rs ss).symm (Sum.inl (show Fin rs.sum from j))))
      have R := congrArg (@col (r::rs)) (enumerate_right r rs (show Fin rs.sum from j))
      change col (enumerate (r::(rs++ss)) (Fin.natAdd r ((appendPositions rs ss).symm (Sum.inl j)))) =
        col (enumerate (r::rs) (Fin.natAdd r j))
      exact L.trans ((congrArg (fun z:ℕ=>z+1) (ih (show Fin rs.sum from j))).trans R.symm)

theorem append_enum_right (rs ss:List ℕ)(j:Fin ss.sum):
    col (enumerate (rs++ss) ((appendPositions rs ss).symm (Sum.inr j))) =
      rs.length + col (enumerate ss j) :=by
  induction rs with
  | nil=>change col (enumerate ss _)=0+col (enumerate ss j)
         rw [zero_add]
         congr 2
         apply Fin.ext
         change 0+j.val=j.val
         omega
  | cons r rs ih=>
    have h:((appendPositions (r::rs) ss).symm (Sum.inr j))=
        Fin.natAdd r ((appendPositions rs ss).symm (Sum.inr j)):=by
      apply Fin.ext
      change (r+rs.sum)+j.val=r+(rs.sum+j.val)
      omega
    rw [h]
    change col (enumerate (r::(rs++ss)) (Fin.natAdd r ((appendPositions rs ss).symm (Sum.inr j))))=_
    rw [enumerate_right]
    change col (enumerate (rs++ss) ((appendPositions rs ss).symm (Sum.inr j)))+1=rs.length+1+_
    rw [ih];omega

theorem enum_col_lt (rs:List ℕ)(i:Fin rs.sum):col (enumerate rs i)<rs.length:=
  ((coords_range rs (row (enumerate rs i)) (col (enumerate rs i))).mp ⟨_,rfl,rfl⟩).choose

#print axioms append_enum_left
#print axioms append_enum_right
end
end KiwiLean.S0047.Allocation
