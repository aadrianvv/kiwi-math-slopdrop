module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerZeroPivotEmbed
public import KiwiLean.SpeyerP2aFullSupport.SpeyerGroundChart

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped BigOperators Classical MonoidAlgebra
variable {n : ℕ}

theorem zeroPivotVec_range {R : Type*} [AddCommGroup R] (p : Fin (n+2)) (x : ZeroSumVec (n+1) R)
    (hx : x.val p=0) : ∃ y, zeroPivotVec p y=x := by
  let y (i : Fin (n+1)) := x.val (p.succAbove i)
  have he : ∑ i,y i=0 := by
    have H : ∑ i,x.val i=0 := x.property
    rw [Fin.sum_univ_succAbove _ p,hx,zero_add] at H
    exact H
  refine ⟨⟨y,he⟩,?_⟩
  apply Subtype.ext; funext i
  rcases eq_or_ne i p with h | h
  · subst i
    change @Fin.insertNth (n+1) (fun _ => R) p 0 y p = x.val p
    rw [Fin.insertNth_apply_same,hx]
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq h
    change @Fin.insertNth (n+1) (fun _ => R) p 0 y (p.succAbove i) = x.val (p.succAbove i)
    rw [Fin.insertNth_apply_succAbove]

theorem zeroPivotReal_inj (p : Fin (n+2)) : Function.Injective (zeroPivotReal p) := by
  intro x y H
  apply Subtype.ext
  have E := zeroPivotVec_inj (R:=ℝ) p (Subtype.ext (congrArg Subtype.val H))
  exact congrArg (fun z : ZeroSumVec n ℝ => z.val) E

theorem rootInZeroPivot_of_realIn (p : Fin (n+2)) (x : RootLattice (n+1))
    (h : rootEmbed (n+1) (Additive.ofMul x) ∈ range (zeroPivotReal p)) :
    ∃ y, zeroPivotRoot p y=x := by
  obtain ⟨y,hy⟩ := h
  have hp := congrArg (fun y : RealZeroSum (n+1) => y.val p) hy
  change @Fin.insertNth (n+1) (fun _ => ℝ) p 0 y.val p = (x.toAdd.val p : ℝ) at hp
  rw [Fin.insertNth_apply_same] at hp
  obtain ⟨z,hz⟩ := zeroPivotVec_range p x.toAdd (by exact_mod_cast hp.symm)
  exact ⟨Multiplicative.ofAdd z,hz⟩

theorem zeroPivot_base_image (M : Matroid (Fin (n+2))) (p : Fin (n+2))
    (hM : M.E = range p.succAbove) {B : Set (Fin (n+1))} :
    (M.comap p.succAbove).IsBase B ↔ M.IsBase (p.succAbove '' B) := by
  have H : p.succAbove '' (p.succAbove ⁻¹' M.E) = M.E := image_preimage_eq_of_subset hM.le
  rw [comap_isBase_iff,H,isBasis_ground_iff]
  have z : p.succAbove ⁻¹' M.E=univ := by
    rw [hM]
    exact eq_univ_of_forall (fun i => ⟨i,rfl⟩)
  simp [z,Fin.succAbove_right_injective.injOn]

theorem zeroPivot_diff (M : Matroid (Fin (n+2))) (p : Fin (n+2))
    (hM : M.E = range p.succAbove) {B C : Set (Fin (n+1))}
    (hB : (M.comap p.succAbove).IsBase B) (hC : (M.comap p.succAbove).IsBase C) :
    zeroPivotVec p (basisDiff (M.comap p.succAbove) hB hC) =
      basisDiff M ((zeroPivot_base_image M p hM).mp hB) ((zeroPivot_base_image M p hM).mp hC) := by
  apply Subtype.ext; funext i
  rcases eq_or_ne i p with h | h
  · subst i
    rw [show (zeroPivotVec p (basisDiff (M.comap p.succAbove) hB hC)).val p = 0 from
      by change @Fin.insertNth (n+1) (fun _ => ℤ) p 0 (basisDiff (M.comap p.succAbove) hB hC).val p=0
         exact Fin.insertNth_apply_same _ _ _]
    change 0=bitVec (p.succAbove '' C) p-bitVec (p.succAbove '' B) p
    have E (A : Set (Fin (n+1))) : p∉p.succAbove '' A := by
      rintro ⟨j,_,hj⟩
      exact Fin.succAbove_ne p j hj
    simp [bitVec,E]
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
    rw [show (zeroPivotVec p (basisDiff (M.comap p.succAbove) hB hC)).val (p.succAbove j) =
      (basisDiff (M.comap p.succAbove) hB hC).val j from by
      change @Fin.insertNth (n+1) (fun _ => ℤ) p 0 (basisDiff (M.comap p.succAbove) hB hC).val (p.succAbove j) = _
      exact Fin.insertNth_apply_succAbove _ _ _ _]
    change bitVec C j-bitVec B j=bitVec (p.succAbove '' C) (p.succAbove j)-bitVec (p.succAbove '' B) (p.succAbove j)
    simp only [bitVec,Fin.succAbove_right_injective.mem_set_image]

theorem zeroPivot_rays (M : Matroid (Fin (n+2))) (p : Fin (n+2))
    (hM : M.E = range p.succAbove) {B : Set (Fin (n+1))} (hB : (M.comap p.succAbove).IsBase B) :
    zeroPivotReal p '' basisRays (M.comap p.succAbove) hB =
      basisRays M ((zeroPivot_base_image M p hM).mp hB) := by
  have E (C : Set (Fin (n+1))) (hC : (M.comap p.succAbove).IsBase C) :
      zeroPivotReal p (intRealEmbed n (basisDiff (M.comap p.succAbove) hB hC)) =
        intRealEmbed (n+1) (basisDiff M ((zeroPivot_base_image M p hM).mp hB)
          ((zeroPivot_base_image M p hM).mp hC)) := by
    have H := zeroPivotRoot_real p (Multiplicative.ofAdd (basisDiff (M.comap p.succAbove) hB hC))
    change intRealEmbed (n+1) (zeroPivotVec p (basisDiff (M.comap p.succAbove) hB hC)) =
      _ at H
    rw [zeroPivot_diff M p hM hB hC] at H
    exact H.symm
  ext v
  constructor
  · rintro ⟨a,⟨C,hC,rfl⟩,rfl⟩
    exact ⟨_,(zeroPivot_base_image M p hM).mp hC,E C hC⟩
  · rintro ⟨D,hD,rfl⟩
    have hCeq : p.succAbove '' (p.succAbove ⁻¹' D)=D := image_preimage_eq_of_subset (hD.subset_ground.trans hM.le)
    let C := p.succAbove ⁻¹' D
    have hC : (M.comap p.succAbove).IsBase C := (zeroPivot_base_image M p hM).mpr (by rwa [hCeq])
    refine ⟨_,⟨C,hC,rfl⟩,(E C hC).trans ?_⟩
    congr 1
    apply Subtype.ext
    change bitVec (p.succAbove '' C)-bitVec (p.succAbove '' B) =
      bitVec D-bitVec (p.succAbove '' B)
    rw [hCeq]

#print axioms zeroPivot_rays
end KiwiLean.Speyer.Structure
