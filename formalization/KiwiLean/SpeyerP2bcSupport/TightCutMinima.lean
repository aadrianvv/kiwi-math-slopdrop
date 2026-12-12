module

public import KiwiLean.SpeyerP2bcSupport.DeficitSplit

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical
variable {E : Type*} [Finite E]

def TightFullLoss (M : Matroid E) (B H : Set E) (X : Set E) : Prop :=
  X.Nonempty ∧ FullLoss M B H X ∧ rankDeficit M X=rankDeficit M H

theorem tightFullLoss_inter (M : Matroid E) (Mcon : CircuitConnected M) {B H X Y : Set E}
    (hB : B.Nonempty) (hH : H.Nonempty) (hd : Disjoint H B) (hE : H∪B=M.E)
    (hb : rankDeficit M H ≤ 1) (hbound : ∀ X ⊆ H, X.Nonempty → rankDeficit M H ≤ rankDeficit M X)
    (hX : TightFullLoss M B H X) (hY : TightFullLoss M B H Y) :
    TightFullLoss M B H (X∩Y) := by
  have E := rankDeficit_modular_card M X Y
  have K := zRank_submod M X Y
  change zRank M (X∩Y)+zRank M (X∪Y) ≤ zRank M X+zRank M Y at K
  have hx := hX.2.2
  have hy := hY.2.2
  have hU := hbound (X∪Y) (union_subset hX.2.1.1 hY.2.1.1) (hX.1.mono subset_union_left)
  have nonempty : (X∩Y).Nonempty := by
    by_contra hn
    have hEmpty := not_nonempty_iff_eq_empty.mp hn
    have d0 : rankDeficit M (X∩Y)=0 := by rw [hEmpty]; simp [rankDeficit,zRank,zCard]
    have hm : zRank M X+zRank M Y=zRank M (X∩Y)+zRank M (X∪Y) := by omega
    have H' := fullLoss_inter_of_modular M B H hX.2.1 hY.2.1 hm
    rw [hEmpty] at H'
    exact fullLoss_empty_not_of_connected M Mcon hB hH hd hE H'
  have hI := hbound (X∩Y) (inter_subset_left.trans hX.2.1.1) nonempty
  have hm : zRank M X+zRank M Y=zRank M (X∩Y)+zRank M (X∪Y) := by omega
  exact ⟨nonempty,fullLoss_inter_of_modular M B H hX.2.1 hY.2.1 hm,by omega⟩

theorem finite_inter_closed_family_has_min (P : Set E → Prop)
    (hP : ∀ X Y, P X → P Y → P (X∩Y)) (hne : ∃ X, P X) :
    ∃ L, P L ∧ ∀ X, P X → L⊆X := by
  classical
  have : Fintype (Set E) := Fintype.ofFinite _
  let S := (Finset.univ : Finset (Set E)).filter P
  have hS : S.Nonempty := by
    obtain ⟨X,hX⟩ := hne
    exact ⟨X,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hX⟩⟩
  obtain ⟨L,hLS,hmin⟩ := Finset.exists_min_image S Set.ncard hS
  have hl := (Finset.mem_filter.mp hLS).2
  refine ⟨L,hl,fun X hx => ?_⟩
  have hI : L∩X∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP L X hl hx⟩
  have H := hmin _ hI
  have K := Set.eq_of_subset_of_ncard_le (inter_subset_left : L∩X⊆L) H
  exact K ▸ inter_subset_right

theorem tightFullLoss_least_containing (M : Matroid E) (Mcon : CircuitConnected M) {B H : Set E}
    (hB : B.Nonempty) (hH : H.Nonempty) (hd : Disjoint H B) (hE : H∪B=M.E)
    (hb : rankDeficit M H ≤ 1) (hbound : ∀ X ⊆ H, X.Nonempty → rankDeficit M H ≤ rankDeficit M X)
    (D : Set E) (hD : D⊆H) :
    ∃ L, TightFullLoss M B H L ∧ D⊆L ∧ ∀ X, TightFullLoss M B H X → D⊆X → L⊆X := by
  obtain ⟨L,hL,hmin⟩ := finite_inter_closed_family_has_min
    (fun X => TightFullLoss M B H X ∧ D⊆X)
    (fun _ _ hX hY => ⟨tightFullLoss_inter M Mcon hB hH hd hE hb hbound hX.1 hY.1,subset_inter hX.2 hY.2⟩)
    ⟨H,⟨hH,⟨Subset.rfl,rfl⟩,rfl⟩,hD⟩
  exact ⟨L,hL.1,hL.2,fun X hx hdx => hmin X ⟨hx,hdx⟩⟩

#print axioms tightFullLoss_least_containing
end KiwiLean.Speyer.Structure.Penultimate
