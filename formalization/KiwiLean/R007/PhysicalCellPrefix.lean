import KiwiLean.R007.PhysicalPrefixPrices
import KiwiLean.R033.GroupStitch
/-! An actual flattened list prefix splits into the errors of all
completed coupled groups plus a genuine prefix of one last group.
The endpoint n=m*l is covered without inventing an additional group. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open Finset Real KiwiLean.R033

def physicalCellError {m l:ℕ} (h:ℕ→ℝ) (hp:∀j,0<h j) (z:Fin m→CellRow l) (i:ℕ):ℝ:=
  if v:i<m*l then h i*centeredGeo (expSuccess (h i) (hp i)) (originalPath z ⟨i,v⟩)-normalPath z ⟨i,v⟩ else 0

theorem actual_cell_index {m l:ℕ} (h:ℕ→ℝ) (hp:∀j,0<h j) (z:Fin m→CellRow l)
    (g:Fin m)(j:Fin l):
    physicalCellError h hp z (g.val*l+j.val)=
    h (rowOffset l g j)*centeredGeo (expSuccess (h (rowOffset l g j)) (hp _)) ((z g).1.2 j)-(z g).2 j:=by
  let k:=finProdFinEquiv (g,j)
  have e:g.val*l+j.val=k.val:=by change _=j.val+l*g.val;ring
  rw [e]
  unfold physicalCellError
  rw [dite_eq_left k.isLt]
  have F:(k.divNat,k.modNat)=(g,j):=finProdFinEquiv.symm_apply_apply (g,j)
  have a:k.divNat=g:=congrArg Prod.fst F
  have b:k.modNat=j:=congrArg Prod.snd F
  simp only [originalPath,normalPath,a,b]
  rfl

theorem actual_group_prefix {m l:ℕ} (h:ℕ→ℝ) (hp:∀j,0<h j) (z:Fin m→CellRow l)
    (g:Fin m)(t:ℕ)(ht:t≤l):
    pref (groupPart (physicalCellError h hp z) l g.val) t=coupledPrefix h hp g t ht (z g):=by
  unfold pref groupPart coupledPrefix centeredStatistic rawNormalTotal keepPrefix
  rw [←sum_sub_distrib]
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  exact actual_cell_index h hp z g (i.castLE ht)

theorem whole_group_prefix {m l:ℕ} (h:ℕ→ℝ) (hp:∀j,0<h j) (z:Fin m→CellRow l) (g:Fin m):
    pref (groupPart (physicalCellError h hp z) l g.val) l=rowResidual h hp g.val (z g):=by
  rw [actual_group_prefix h hp z g l le_rfl]
  rfl

theorem prefix_position {m l:ℕ} (hm:0<m)(hl:0<l) (n:ℕ)(hn:n≤m*l):
    ∃g:Fin m,∃t:Fin (l+1),n=g.val*l+t.val:=by
  by_cases e:n=m*l
  · obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    exact ⟨⟨a,Nat.lt_succ_self _⟩,⟨l,Nat.lt_succ_self _⟩,by rw [e,Nat.succ_mul]⟩
  · have ne:n<m*l:=lt_of_le_of_ne hn e
    have div:n/l<m:=(Nat.div_lt_iff_lt_mul hl).mpr ne
    exact ⟨⟨n/l,div⟩,⟨n%l,Nat.lt_succ_of_lt (Nat.mod_lt _ hl)⟩,(Nat.div_add_mod' n l).symm⟩

theorem physical_prefix_split {m l:ℕ} (h:ℕ→ℝ) (hp:∀j,0<h j) (z:Fin m→CellRow l)
    (g:Fin m)(t:ℕ)(ht:t≤l):
    pref (physicalCellError h hp z) (g.val*l+t)=
      (∑j:Fin g.val,rowResidual h hp (j.val) (z (j.castLE g.isLt.le)))+coupledPrefix h hp g t ht (z g):=by
  rw [prefix_flatten,actual_group_prefix h hp z g t ht]
  congr 1
  unfold pref
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  exact whole_group_prefix h hp z (j.castLE g.isLt.le)

#print axioms physical_prefix_split
end KiwiLean.R007.BlockFourier
