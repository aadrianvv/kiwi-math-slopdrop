import KiwiLean.S0047.EnlargedTwistedDeepNarrowCapacity
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Finset
open scoped BigOperators
theorem deep_narrow_cut_of_local_bounds {m r K w y t:ℕ} (caps:Fin w→ℕ)
    (K2:2≤K)(rp:0<r)(fit:r≤w)(yp:0<y)(yK:y≤K)(tK:t≤K)
    (_cpos:∀j,0<caps j)(cy:∀j,caps j≤y)
    (mono:∀i j:Fin w,i<j→caps j≤caps i)
    (B1: exactCutBound (slimPalette K m r) t≤
      min t (K-slimA K)+min t (K-slimB K)+r*min t (K-1)+
      Adaptive.concentrated K t ((staircase m).card+r-3-(K-slimA K)-(K-slimB K)-r*(K-1)))
    (B2:∀ y:ℕ,0<y→y≤K→exactCutBound (slimPalette K m r) t≤
      min t (K-slimA K)+min t (y-slimB K)+Adaptive.concentrated (K-1) (min t (K-1))
      ((staircase m).card+r-3-(K-slimA K)-(y-slimB K)))
    (mass:let z:=fun j=>caps j-slimShort r j
      (K-slimA K)+(y-slimB K)+(∑j,z j)=(staircase m).card+r-3):
    exactCutBound (slimPalette K m r) t≤
      min t (K-slimA K)+min t (y-slimB K)+∑j:Fin w,min t (caps j-slimShort r j):=by
  classical
  let z:=fun j:Fin w=>caps j-slimShort r j
  let A:=(staircase m).card+r-3
  let f:=K-slimA K
  let b:=slimB K
  change f+(y-b)+(∑j,z j)=A at mass
  change _≤min t f+min t (y-b)+∑j,min t (z j)
  let sel:Finset (Fin w):=univ.filter (fun j=>j.val<r)
  have ss:∀j:Fin w,j∈sel↔j.val<r:=by intro j;simp [sel]
  have sr:sel.card=r:=by
    calc sel.card=Fintype.card {i:Fin w // i.val<r}:= (Fintype.card_of_subtype _ (fun j=>by simp [sel])).symm
         _=r:=Fintype.card_fin_lt_of_le fit
  change _≤min t f+min t (K-b)+r*min t (K-1)+Adaptive.concentrated K t (A-f-(K-b)-r*(K-1)) at B1
  change ∀ y:ℕ,0<y→y≤K→exactCutBound (slimPalette K m r) t≤
    min t f+min t (y-b)+Adaptive.concentrated (K-1) (min t (K-1)) (A-f-(y-b)) at B2
  by_cases all:∀j∈sel,caps j=K
  · have hw:0<w:=by omega
    let j:Fin w:=⟨0,hw⟩
    have jsel:j∈sel:=(ss j).mpr rp
    have yEq:y=K:=by have J:=cy j;rw [all j jsel] at J;omega
    have zEq (j:Fin w)(hj:j∈sel):z j=K-1:=by simp [z,slimShort,(ss j).mp hj,all j hj]
    have sm:(∑j∈sel,z j)=r*(K-1):=calc
      _ = ∑_j∈sel,(K-1) := sum_congr rfl zEq
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,sr]
    have sc:(∑j∈sel,min t (z j))=r*min t (K-1):=calc
      _ = ∑_j∈sel,min t (K-1) := sum_congr rfl (fun j hj=>congrArg (min t) (zEq j hj))
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,sr]
    have split:=sel.sum_add_sum_compl z
    have massRest:A-f-(K-b)-r*(K-1)≤∑j∈selᶜ,z j:=by rw [sm] at split;rw [yEq] at mass;omega
    have clip:=clipped_finset selᶜ z (by omega:0<K) tK
      (fun j _=>(Nat.sub_le _ _).trans ((cy j).trans yK)) massRest
    have scSplit:=sel.sum_add_sum_compl (fun j=>min t (z j))
    rw [sc] at scSplit
    rw [yEq]
    exact B1.trans (by omega)
  · push Not at all
    obtain ⟨i,hi,hiK⟩:=all
    have iR:i.val<r:=(ss i).mp hi
    have cK:caps i<K:=lt_of_le_of_ne ((cy i).trans yK) hiK
    have zB(j:Fin w):z j≤K-1:=by
      by_cases hj:j.val<r
      · have J: caps j≤K:=(cy j).trans yK
        simp only [z,slimShort,ite_eq_left hj];omega
      · have IJ:i<j:=by exact show i.val<j.val from by omega
        have J:=mono i j IJ
        simp only [z,slimShort,ite_eq_right hj,Nat.sub_zero];omega
    let t':=min t (K-1)
    have massTail:A-f-(y-b)≤∑j,z j:=by omega
    have clip:=clipped_finset (univ:Finset (Fin w)) z (by omega:0<K-1)
      (min_le_right t (K-1)) (fun j _=>zB j) massTail
    have eq:∀j:Fin w,min t' (z j)=min t (z j):=by
      intro j;dsimp [t'];rw [min_assoc,min_eq_right (zB j)]
    have clip':Adaptive.concentrated (K-1) (min t (K-1)) (A-f-(y-b))≤∑ j:Fin w,min t (z j):=by
      calc
        _ ≤ ∑j:Fin w,min t' (z j) := clip
        _ = _ := sum_congr rfl (fun j _=>eq j)
    exact (B2 y yp yK).trans (by omega)


#print axioms deep_narrow_cut_of_local_bounds
end
end KiwiLean.S0047.ColumnLR
