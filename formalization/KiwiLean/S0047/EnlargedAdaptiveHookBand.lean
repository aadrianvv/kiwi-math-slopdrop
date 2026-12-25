import KiwiLean.S0047.EnlargedMarkedSubdiagram
import KiwiLean.S0047.EnlargedBandSrcBandBandGluing
import KiwiLean.S0047.EnlargedBandSrcBandBandAllocationLists
import KiwiLean.S0047.EnlargedBandSrcBandBandCriterion
import KiwiLean.S0047.EnlargedAdaptiveHookTypes
/-! An arbitrary marked band is enough when its complementary actual
LR shape is cyclically regular. The one-tall-column band gives a check
for every intermediate-index wide hook. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare ColumnLR Representation Shape Cut

theorem signed_of_regular_split {n M b δ:ℕ} (hm:10≤M) (t:Tableau n (candidate M b δ))
    (μ:YoungDiagram) (V:Tableau n μ) (L:List (ℕ×ℕ)) (E:out L=μ)
    (reg:RegularCyclicShape (M-2) (inn L)) (size:(wt L).card=candidateBandSize t)
    (band:∀u:Tableau (candidateBandSize t) (wt L),∃f:IntertwiningMap (spechtRep u)
      (cyclic (wordRep _ _) (candidateBandWord (by omega:4≤M) t)).toRepresentation,f≠0):
    ∀p,0<signedMultiplicity t V p:=by
  have ns:μ.card=n:=by simpa using (Fintype.card_congr V).symm
  have ts:(inn L).card=(staircase (M-2)).card:=by
    have H:=(Classical.choice (column_lr L)).card_eq
    rw [E,size,ns] at H
    have G:=candidateBandSize_add t
    omega
  let a:Nat.Partition (staircase (M-2)).card :=(inn L).toPartition ts
  let c:Nat.Partition (candidateBandSize t):=(wt L).toPartition size
  let z:Nat.Partition n:=μ.toPartition ns
  have A:YoungDiagram.ofPartition a=inn L:=YoungDiagram.ofPartition_toPartition _
  have Q:YoungDiagram.ofPartition c=wt L:=YoungDiagram.ofPartition_toPartition _
  have Z:YoungDiagram.ofPartition z=μ:=YoungDiagram.ofPartition_toPartition _
  have aR:Cut.RegularCyclicShape (M-2) (partitionDiagram a):=by
    change Cut.RegularCyclicShape _ (YoungDiagram.ofPartition _)
    rwa [A]
  have cy:=BaseCert.all_regular_staircases (M-2) (by omega) _ aR (partitionTableau a)
  have f:∃f:IntertwiningMap (spechtRep (partitionTableau c))
    (cyclic (wordRep _ _) (candidateBandWord (by omega:4≤M) t)).toRepresentation,f≠0:=by
    change partitionDiagram c=wt L at Q
    rw [←Q] at band
    exact band _
  have G:=marked_column_signed (by omega:4≤M) t a c z L A Q (Z.trans E.symm) cy f
  intro p
  rw [←signedMultiplicity_shape rfl Z t t (partitionTableau z) V p]
  exact G p


lemma hook_physical_band {n M b δ r d:ℕ} (hm:10≤M) (de:δ≤1) (radd:r=2*b+δ)
    (dp:0<d) (du:d≤4) (t:Tableau n (candidate M b δ))
    (u:Tableau (candidateBandSize t) (hookArms (2*M-1-d) (d+2*r-1))):
    ∃f:IntertwiningMap (spechtRep u) (cyclic (wordRep _ _) (candidateBandWord (by omega:4≤M) t)).toRepresentation,f≠0:=by
  let k:=2*M-1
  let X:=hookArms (k-d) (d+2*r-1)
  have size:X.card=k+2*r ∧ rowPrefix X d=k ∧ bandCapacity X d 1=r:=hook_band_exact k d r dp (by dsimp only [k];omega)
  obtain ⟨s,e,ps,inc,sc,ec,p1,p2,ab,ex,away,ev,wi,⟨E,Er,Ec⟩,⟨J,Jr,Jc⟩⟩:=
    band_subdiagram_columns X k r d 1 dp size.2.1.ge (by dsimp only [k];omega) size.2.2.ge
  have eq:s.cells=X.cells:=Finset.eq_of_subset_of_card_le inc (sc.trans size.1.symm).ge
  have eq':s=X:=SetLike.ext fun i=>by change i∈s.cells ↔ i∈X.cells; rw [eq]
  subst s
  let a:=canonicalTableau (ShortColumns.shape b δ) ((ShortColumns.card b δ de).trans radd.symm)
  exact candidateBandWord_support_of_columns (by omega:4≤M) de radd du t a a ps
    p1 p2 ab ex away X e ec ev (by omega) E Er Ec J Jr Jc u

theorem high_hook_physical {n m b δ r x h:ℕ} (hm:10≤m) (de:δ≤1) (radd:r=2*b+δ)
    (width:2*m-3≤x) (pay:2*r+7≤h)
    (t:Tableau n (candidate m b δ)) (μ:YoungDiagram) (V:Tableau n μ)
    (eq:μ=hookArms (x-1) (h-1)):∀p,0<signedMultiplicity t V p:=by
  let k:=2*m-1
  have choice:∃d:ℕ,0<d ∧ d≤4 ∧ 2≤x-(k-d) ∧ x-(k-d)≠m-2:=by
    dsimp only [k]
    by_cases H:x-(2*m-1-4)=m-2
    · exact ⟨3,by decide,by decide,by omega,by omega⟩
    · exact ⟨4,by decide,by decide,by omega,H⟩
  obtain ⟨d,dp,du,fit,neq⟩:=choice
  let a:=h-(d+2*r);let q:=k-d;let u:=x-1-q
  have a3:3≤a:=by dsimp only [a];omega
  have bpos:0<d+2*r:=by omega
  let L:=hookJoin a (d+2*r) u q
  obtain ⟨I,B,C⟩:=hook_join_rows a (d+2*r) u q (by omega) bpos
  have A:out L=μ:=by rw [eq,C]; dsimp only [u,q,a,k] at *;congr 1 <;>omega
  have reg:RegularCyclicShape (m-2) (inn L):=by
    rw [I];unfold RegularCyclicShape
    rw [hookArms_width,mem_hookArms,mem_hookArms]
    refine ⟨Or.inl ⟨by omega,rfl⟩,Or.inr ⟨rfl,by decide,?_⟩,Or.inr ?_⟩ <;>dsimp only [u,q] at * <;>omega
  have S:(wt L).card=candidateBandSize t:=by
    rw [B,hookArms_card,candidateBandSize_eq (by omega:4≤m) de radd t]
    dsimp only [q,k] at *;omega
  apply signed_of_regular_split hm t μ V L A reg S
  rw [B]
  exact hook_physical_band hm de radd dp du t

#print axioms high_hook_physical
end
end KiwiLean.S0047.Marked
