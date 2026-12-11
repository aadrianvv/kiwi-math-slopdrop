module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotBitSets
public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotTangent

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {m n : ℕ}

theorem merge_basisDiff_real (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (delta : ℤ) (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) (D : Matroid (Fin (m+n+1)))
    {B B' : Set (Fin (m+1))} {C C' : Set (Fin (n+1))} {F F' : Set (Fin (m+n+1))}
    (hB : M.IsBase B) (hB' : M.IsBase B') (hC : N.IsBase C) (hC' : N.IsBase C')
    (hF : D.IsBase F) (hF' : D.IsBase F')
    (H : bitVec F = mergedBits p q r delta B C) (H' : bitVec F' = mergedBits p q r delta B' C') :
    mergeRealLin p q r (intRealEmbed m (basisDiff M hB hB'),intRealEmbed n (basisDiff N hC hC')) =
      intRealEmbed (m+n) (basisDiff D hF hF') := by
  have K := merge_root_real_comm p q r
    (Multiplicative.ofAdd (basisDiff M hB hB'), Multiplicative.ofAdd (basisDiff N hC hC'))
  change intRealEmbed (m+n) (mergePivotChart p q r (basisDiff M hB hB',basisDiff N hC hC')) = _ at K
  rw [merge_basisDiff_of_bits p q r delta M N D hB hB' hC hC' hF hF' H H'] at K
  exact K.symm

theorem merge_projected_rays (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (delta : ℤ) (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) (D : Matroid (Fin (m+n+1)))
    {B : Set (Fin (m+1))} {C : Set (Fin (n+1))} {F : Set (Fin (m+n+1))}
    (hB : M.IsBase B) (hC : N.IsBase C) (hF : D.IsBase F)
    (H0 : bitVec F = mergedBits p q r delta B C)
    (K : Set (RealZeroSum m × RealZeroSum n))
    (hs : ∀ (B' : Set (Fin (m+1))) (C' : Set (Fin (n+1))) (hB' : M.IsBase B') (hC' : N.IsBase C'),
      (intRealEmbed m (basisDiff M hB hB'),intRealEmbed n (basisDiff N hC hC'))∈K →
      ∃ F', D.IsBase F' ∧ bitVec F'=mergedBits p q r delta B' C')
    (hr : ∀ F', D.IsBase F' →
      ∃ (B' : Set (Fin (m+1))) (C' : Set (Fin (n+1))) (hB' : M.IsBase B') (hC' : N.IsBase C'),
        (intRealEmbed m (basisDiff M hB hB'),intRealEmbed n (basisDiff N hC hC'))∈K ∧
        bitVec F'=mergedBits p q r delta B' C') :
    mergeRealLin p q r '' ((basisRays M hB ×ˢ basisRays N hC)∩K) = basisRays D hF := by
  ext v
  constructor
  · rintro ⟨⟨a,b⟩,⟨⟨⟨B',hB',rfl⟩,⟨C',hC',rfl⟩⟩,hK⟩,rfl⟩
    obtain ⟨F',hF',H'⟩ := hs B' C' hB' hC' hK
    exact ⟨F',hF',merge_basisDiff_real p q r delta M N D hB hB' hC hC' hF hF' H0 H'⟩
  · rintro ⟨F',hF',rfl⟩
    obtain ⟨B',C',hB',hC',hK,H'⟩ := hr F' hF'
    refine ⟨_,⟨⟨⟨B',hB',rfl⟩,⟨C',hC',rfl⟩⟩,hK⟩,?_⟩
    exact merge_basisDiff_real p q r delta M N D hB hB' hC hC' hF hF' H0 H'

#print axioms merge_projected_rays
end KiwiLean.Speyer.Structure
