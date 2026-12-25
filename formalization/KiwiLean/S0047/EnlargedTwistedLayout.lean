import KiwiLean.S0047.EnlargedTwistJoinPhysical
import KiwiLean.S0047.EnlargedColumnLoads
import KiwiLean.S0047.EnlargedProjectedShape
import KiwiLean.S0047.EnlargedAdjacentMasked

/-! Shape-level twisted induction on actual physical source groups. The reverse row weights
allow top, middle and bottom groups to use the usual decreasing sum-of-letters intervals.
All LR intertwiners are produced from the three literal column-load arrays; none are inputs. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Contraction IntervalPacket Shape Finset
open scoped BigOperators

def reverseRow {D : ℕ} (i:Fin D):ℕ:=D-i.val

theorem reverse_pair_balance {D:ℕ} (i:Fin (D*D)):
    pairWeight reverseRow reverseRow i+Balance.output i=2*D+1:=by
  let z:Fin D × Fin D:=finProdFinEquiv.symm i
  have a:=z.1.isLt
  have b:=z.2.isLt
  change D-z.1.val+(D-z.2.val)+(z.1.val+z.2.val+1)=_
  omega

theorem twisted_layout {w D k h L U:ℕ} {β γ δ ε α:YoungDiagram}
    (cols:β.transpose.rowLens++γ.transpose.rowLens=ε.transpose.rowLens)
    (allCols:ε.transpose.rowLens++δ.transpose.rowLens=α.transpose.rowLens)
    (self:α.transpose=α) (heightE:ε.colLen 0≤D) (heightA:α.colLen 0≤D)
    (botBound:∀j,ε.transpose.rowLens.length≤j→α.colLen j≤k)
    (topLen:k=β.transpose.rowLens.length)
    (x y z:Fin w→ℕ) (topHeight:(layout x).colLen 0<h)
    (botHeight:h≤(layout z).colLen 0)
    (p q r:Bool) (H J K:Fin (D*D)→Prop)
    (ord:L≤U) (topLo:∀i,H i→U<Balance.output i)
    (midHi:∀i,J i→Balance.output i≤U) (midLo:∀i,J i→L<Balance.output i)
    (botHi:∀i,K i→Balance.output i≤L)
    (top:Masked H β (layout x) p) (mid:Masked J γ (layout y) q)
    (bottom:Masked K δ (layout z) r):
    Both α (layout (fun j=>x j+y j+z j)).transpose:=by
  obtain ⟨sx,hβ,ft⟩:=top
  obtain ⟨sy,hγ,fm⟩:=mid
  obtain ⟨sz,hδ,fb⟩:=bottom
  let xy:=fun j=>x j+y j
  let xyz:=fun j=>x j+y j+z j
  have xyc:(layout xy).card=β.card+γ.card:=by
    simp only [xy,layout_size,Finset.sum_add_distrib] at sx sy ⊢
    omega
  have xyzc:(layout xyz).card=(β.card+γ.card)+δ.card:=by
    simp only [xyz,layout_size,Finset.sum_add_distrib] at sx sy sz ⊢
    omega
  have ee:β.card+γ.card=ε.card:=by
    simpa only [List.sum_append,YoungDiagram.sum_rowLens_eq_card,YoungDiagram.card_transpose] using congrArg List.sum cols
  have aa:ε.card+δ.card=α.card:=by
    simpa only [List.sum_append,YoungDiagram.sum_rowLens_eq_card,YoungDiagram.card_transpose] using congrArg List.sum allCols
  have ac:α.card=(β.card+γ.card)+δ.card:=by omega
  let a:=canonicalTableau α ac
  let atp:=canonicalTableau β rfl
  let amd:=canonicalTableau γ rfl
  let abt:=canonicalTableau δ rfl
  let A:Nat.Partition β.card:=(layout x).toPartition sx.symm
  let B:Nat.Partition γ.card:=(layout y).toPartition sy.symm
  let C:Nat.Partition δ.card:=(layout z).toPartition sz.symm
  let P:Nat.Partition (β.card+γ.card):=(layout xy).toPartition xyc
  let Q:Nat.Partition ((β.card+γ.card)+δ.card):=(layout xyz).toPartition xyzc
  have E₁:YoungDiagram.ofPartition A=layout x:=YoungDiagram.ofPartition_toPartition _
  have E₂:YoungDiagram.ofPartition B=layout y:=YoungDiagram.ofPartition_toPartition _
  have E₃:YoungDiagram.ofPartition C=layout z:=YoungDiagram.ofPartition_toPartition _
  have E₄:YoungDiagram.ofPartition P=layout xy:=YoungDiagram.ofPartition_toPartition _
  have E₅:YoungDiagram.ofPartition Q=layout xyz:=YoungDiagram.ofPartition_toPartition _
  obtain ⟨F,sF⟩:=allocated_quotient A B P (joint x y) (by simpa only [joint_left] using E₁)
    (by simpa only [joint_right] using E₂) (by simpa only [joint_out,xy] using E₄)
  obtain ⟨G,sG⟩:=allocated_quotient P C Q (joint xy z) (by simpa only [joint_left] using E₄)
    (by simpa only [joint_right] using E₃) (by simpa only [joint_out,xy,xyz] using E₅)
  rw [←E₁] at ft
  rw [←E₂] at fm
  rw [←E₃] at fb
  have Hq:=three_physical_twisted atp amd abt a self cols allCols hβ hγ hδ heightE heightA botBound topLen A B C P Q
    (by simpa only [E₃] using botHeight) (by simpa only [E₁] using topHeight) F sF G sG
    p q r H J K reverseRow reverseRow (2*D+1-U) (2*D+1-L) (by omega)
    (fun i hi=>by have s:=topLo i hi;have e:=reverse_pair_balance i;omega)
    (fun i hi=>by have s:=midLo i hi;have e:=reverse_pair_balance i;omega)
    (fun i hi=>by have s:=midHi i hi;have e:=reverse_pair_balance i;omega)
    (fun i hi=>by have s:=botHi i hi;have e:=reverse_pair_balance i;omega)
    (ft _ atp _) (fm _ amd _) (fb _ abt _)
  intro flip
  change Occurs α (layout xyz).transpose flip
  rw [←E₅]
  exact Occurs.from_one a (transposeTableau (partitionTableau Q)) (Hq flip)

#print axioms twisted_layout
end
end KiwiLean.S0047.ColumnLR
