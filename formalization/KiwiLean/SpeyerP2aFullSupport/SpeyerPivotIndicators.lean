module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotChartsCompatibility
public import KiwiLean.SpeyerP2aFullSupport.SpeyerCenteredCuts

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped BigOperators Classical
variable {m n : ℕ}

noncomputable def mergedBits (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (delta : ℤ) (B : Set (Fin (m+1))) (C : Set (Fin (n+1))) :
    Fin (m+n+1) → ℤ :=
  @Fin.insertNth (m+n) (fun _ => ℤ) r (bitVec B p + bitVec C q - delta)
    (fun i => Sum.elim (fun a => bitVec B (p.succAbove a)) (fun b => bitVec C (q.succAbove b))
      (finSumFinEquiv.symm i))

theorem mergedBits_delta_cancel (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (delta : ℤ) (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1)))
    {B B' : Set (Fin (m+1))} {C C' : Set (Fin (n+1))}
    (hB : M.IsBase B) (hB' : M.IsBase B') (hC : N.IsBase C) (hC' : N.IsBase C') :
    (mergePivotChart p q r (basisDiff M hB hB',basisDiff N hC hC')).val =
      mergedBits p q r delta B' C' - mergedBits p q r delta B C := by
  funext i
  rcases eq_or_ne i r with rfl | hi
  · rw [mergePivot_at]
    simp only [mergedBits,Pi.sub_apply,Fin.insertNth_apply_same]
    change (bitVec B' p - bitVec B p) + (bitVec C' q - bitVec C q) =
      bitVec B' p + bitVec C' q - delta - (bitVec B p + bitVec C q - delta)
    ring
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hi
    rw [mergePivot_off]
    simp only [mergedBits,Pi.sub_apply,Fin.insertNth_apply_succAbove]
    cases finSumFinEquiv.symm i <;> rfl

theorem merge_basisDiff_of_bits (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (delta : ℤ) (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) (D : Matroid (Fin (m+n+1)))
    {B B' : Set (Fin (m+1))} {C C' : Set (Fin (n+1))} {F F' : Set (Fin (m+n+1))}
    (hB : M.IsBase B) (hB' : M.IsBase B') (hC : N.IsBase C) (hC' : N.IsBase C')
    (hF : D.IsBase F) (hF' : D.IsBase F')
    (H : bitVec F = mergedBits p q r delta B C) (H' : bitVec F' = mergedBits p q r delta B' C') :
    mergePivotChart p q r (basisDiff M hB hB',basisDiff N hC hC') = basisDiff D hF hF' := by
  apply Subtype.ext
  rw [mergedBits_delta_cancel p q r delta M N hB hB' hC hC',←H,←H']
  rfl

def pivotEval {n : ℕ} (p : Fin (n+1)) : RealZeroSum n →ₗ[ℝ] ℝ where
  toFun x := x.val p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bitVec_pivot_eval {n : ℕ} (p : Fin (n+1)) (M : Matroid (Fin (n+1)))
    {B : Set (Fin (n+1))} (hB : M.IsBase B) {x : RealZeroSum n} (hx : x∈basisRays M hB) :
    (bitVec B p : ℝ)+pivotEval p x=0 ∨ (bitVec B p : ℝ)+pivotEval p x=1 := by
  obtain ⟨C,hC,rfl⟩ := hx
  change (bitVec B p : ℝ)+((bitVec C p-bitVec B p : ℤ):ℝ)=0 ∨
    (bitVec B p : ℝ)+((bitVec C p-bitVec B p : ℤ):ℝ)=1
  push_cast
  by_cases h : p∈C <;> simp [bitVec,h]

#print axioms merge_basisDiff_of_bits
end KiwiLean.Speyer.Structure
