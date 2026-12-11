module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotIndexInjective
public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotMiddleCap

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {m n : ℕ}

abbrev BasesOn {α : Type*} (M : Matroid α) := {B : Set α // M.IsBase B}

noncomputable def pivot_bases_equiv {α β γ : Type*} (M : Matroid α) (N : Matroid β) (D : Matroid γ)
    (Q : Set α → Set β → Prop) (f : Set α → Set β → Set γ)
    (hf : ∀ F, D.IsBase F ↔ ∃ B C, M.IsBase B ∧ N.IsBase C ∧ Q B C ∧ F=f B C)
    (hi : ∀ B B' C C', M.IsBase B → M.IsBase B' → N.IsBase C → N.IsBase C' →
      Q B C → Q B' C' → f B C=f B' C' → B=B' ∧ C=C') :
    {z : BasesOn M × BasesOn N // Q z.1.val z.2.val} ≃ BasesOn D := by
  let g (z : {z : BasesOn M × BasesOn N // Q z.1.val z.2.val}) : BasesOn D :=
    ⟨f z.val.1.val z.val.2.val, (hf _).mpr ⟨_,_,z.val.1.property,z.val.2.property,z.property,rfl⟩⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro x y he
    have H := hi _ _ _ _ x.val.1.property y.val.1.property x.val.2.property y.val.2.property
      x.property y.property (congrArg Subtype.val he)
    exact Subtype.ext (Prod.ext (Subtype.ext H.1) (Subtype.ext H.2))
  · intro F
    obtain ⟨B,C,hB,hC,hQ,hF⟩ := (hf F.val).mp F.property
    exact ⟨⟨(⟨B,hB⟩,⟨C,hC⟩),hQ⟩,Subtype.ext hF.symm⟩

noncomputable def series_bases_equiv (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) (hM : M.E=univ) (hN : N.E=univ)
    (hp : ¬M.IsColoop p) (hq : ¬N.IsColoop q) :
    {z : BasesOn M × BasesOn N // ¬(p∈z.1.val ∧ q∈z.2.val)} ≃
      BasesOn (gluedSeries M N hM hN p q r hp hq) := by
  refine pivot_bases_equiv M N _ _ _ (gluedSeries_bases M N hM hN p q r hp hq) ?_
  intro B B' C C' hB hB' hC hC' H H' E
  exact merge_bits_pair_injective p q r M N hB hB' hC hC' 0 0
    ((pivot_series_bits p q r B C H).symm.trans ((congrArg bitVec E).trans (pivot_series_bits p q r B' C' H')))

noncomputable def parallel_bases_equiv (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) (hM : M.E=univ) (hN : N.E=univ)
    (hp : M.IsNonloop p) (hq : N.IsNonloop q) :
    {z : BasesOn M × BasesOn N // p∈z.1.val ∨ q∈z.2.val} ≃
      BasesOn (gluedParallel M N hM hN p q r hp hq) := by
  refine pivot_bases_equiv M N _ _ _ (gluedParallel_bases M N hM hN p q r hp hq) ?_
  intro B B' C C' hB hB' hC hC' H H' E
  exact merge_bits_pair_injective p q r M N hB hB' hC hC' 1 1
    ((pivot_parallel_bits p q r B C H).symm.trans ((congrArg bitVec E).trans (pivot_parallel_bits p q r B' C' H')))

noncomputable def middle_bases_equiv (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) (hM : M.E=univ) (hN : N.E=univ)
    (hp : ¬M.IsColoop p) (hq : ¬N.IsColoop q) (hn : M.IsNonloop p) :
    {z : BasesOn M × BasesOn N // (p∈z.1.val ∨ q∈z.2.val) ∧ ¬(p∈z.1.val ∧ q∈z.2.val)} ≃
      BasesOn ((gluedSeries M N hM hN p q r hp hq) ／ {r}) := by
  refine pivot_bases_equiv M N ((gluedSeries M N hM hN p q r hp hq) ／ {r})
    (fun B C => (p∈B ∨ q∈C) ∧ ¬(p∈B ∧ q∈C))
    (fun B C => (pivotIndexLeft p r '' B ∪ pivotIndexRight q r '' C) \ {r}) ?_ ?_
  · intro X
    simpa only [and_assoc] using gluedTwoSum_bases M N hM hN p q r hp hq hn X
  · intro B B' C C' hB hB' hC hC' H H' E
    exact merge_bits_pair_injective p q r M N hB hB' hC hC' 1 1
      ((pivot_twoSum_bits p q r B C H).symm.trans ((congrArg bitVec E).trans (pivot_twoSum_bits p q r B' C' H')))

#print axioms series_bases_equiv
#print axioms parallel_bases_equiv
#print axioms middle_bases_equiv
end KiwiLean.Speyer.Structure
