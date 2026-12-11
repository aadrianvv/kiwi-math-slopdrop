module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotTorus
public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotTangent

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators MonoidAlgebra
variable {n : ℕ}

def zeroPivotVec {R : Type*} [AddCommGroup R] (p : Fin (n+2)) (x : ZeroSumVec n R) :
    ZeroSumVec (n+1) R :=
  ⟨@Fin.insertNth (n+1) (fun _ => R) p 0 x.val,by
    change ∑ i,@Fin.insertNth (n+1) (fun _ => R) p 0 x.val i=0
    rw [Fin.sum_univ_succAbove _ p,Fin.insertNth_apply_same]
    simp_rw [Fin.insertNth_apply_succAbove]
    rw [zero_add]
    exact x.property⟩

theorem zeroPivotVec_inj {R : Type*} [AddCommGroup R] (p : Fin (n+2)) :
    Function.Injective (zeroPivotVec (R:=R) p) := by
  intro x y H
  apply Subtype.ext; funext i
  have K := congrArg (fun w : ZeroSumVec (n+1) R => w.val (p.succAbove i)) H
  simpa only [zeroPivotVec,Fin.insertNth_apply_succAbove] using K

def zeroPivotRoot (p : Fin (n+2)) : RootLattice n →* RootLattice (n+1) where
  toFun x := Multiplicative.ofAdd (zeroPivotVec p x.toAdd)
  map_one' := by
    change zeroPivotVec (R:=ℤ) p 0=0
    apply Subtype.ext; funext i
    rcases eq_or_ne i p with rfl | h
    · simp [zeroPivotVec]
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
      simp [zeroPivotVec]
  map_mul' x y := by
    change zeroPivotVec p (x.toAdd+y.toAdd) = zeroPivotVec p x.toAdd+zeroPivotVec p y.toAdd
    apply Subtype.ext; funext i
    rcases eq_or_ne i p with rfl | h
    · simp [zeroPivotVec]
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
      change @Fin.insertNth (n+1) (fun _ => ℤ) p 0 (fun i => x.toAdd.val i+y.toAdd.val i) (p.succAbove j) =
        @Fin.insertNth (n+1) (fun _ => ℤ) p 0 x.toAdd.val (p.succAbove j) +
          @Fin.insertNth (n+1) (fun _ => ℤ) p 0 y.toAdd.val (p.succAbove j)
      simp only [Fin.insertNth_apply_succAbove]

theorem zeroPivotRoot_inj (p : Fin (n+2)) : Function.Injective (zeroPivotRoot p) :=
  fun _ _ H => zeroPivotVec_inj p H

def zeroPivotReal (p : Fin (n+2)) : RealZeroSum n →ₗ[ℝ] RealZeroSum (n+1) where
  toFun x := let w := zeroPivotVec p (⟨x.val,x.property⟩ : ZeroSumVec n ℝ)
    ⟨w.val,w.property⟩
  map_add' x y := by
    apply Subtype.ext; funext i
    rcases eq_or_ne i p with h | h
    · subst i
      change @Fin.insertNth (n+1) (fun _ => ℝ) p 0 (x+y).val p =
        @Fin.insertNth (n+1) (fun _ => ℝ) p 0 x.val p+@Fin.insertNth (n+1) (fun _ => ℝ) p 0 y.val p
      simp
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
      change @Fin.insertNth (n+1) (fun _ => ℝ) p 0 (x+y).val (p.succAbove j) =
        @Fin.insertNth (n+1) (fun _ => ℝ) p 0 x.val (p.succAbove j)+
          @Fin.insertNth (n+1) (fun _ => ℝ) p 0 y.val (p.succAbove j)
      simp only [Fin.insertNth_apply_succAbove]
      rfl
  map_smul' c x := by
    apply Subtype.ext; funext i
    rcases eq_or_ne i p with h | h
    · subst i
      change @Fin.insertNth (n+1) (fun _ => ℝ) p 0 (c•x).val p =
        c*@Fin.insertNth (n+1) (fun _ => ℝ) p 0 x.val p
      simp
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
      change @Fin.insertNth (n+1) (fun _ => ℝ) p 0 (c•x).val (p.succAbove j) =
        c*@Fin.insertNth (n+1) (fun _ => ℝ) p 0 x.val (p.succAbove j)
      simp only [Fin.insertNth_apply_succAbove]
      rfl

theorem zeroPivotRoot_real (p : Fin (n+2)) (x : RootLattice n) :
    rootEmbed (n+1) (Additive.ofMul (zeroPivotRoot p x)) = zeroPivotReal p (rootEmbed n (Additive.ofMul x)) := by
  apply Subtype.ext; funext i
  change ((@Fin.insertNth (n+1) (fun _ => ℤ) p 0 x.toAdd.val i : ℤ):ℝ) =
    @Fin.insertNth (n+1) (fun _ => ℝ) p 0 (fun j => (x.toAdd.val j:ℝ)) i
  rcases eq_or_ne i p with rfl | h
  · simp
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
    rw [Fin.insertNth_apply_succAbove,Fin.insertNth_apply_succAbove]

theorem torusUnit_zeroPivot (p : Fin (n+2)) (T : Fin (n+2) → ℝˣ) (x : RootLattice n) :
    torusUnit T (zeroPivotRoot p x) = torusUnit (T ∘ p.succAbove) x := by
  change (∏ i,T i^(@Fin.insertNth (n+1) (fun _ => ℤ) p 0 x.toAdd.val i)) =
    ∏ j,T (p.succAbove j)^x.toAdd.val j
  rw [Fin.prod_univ_succAbove _ p,Fin.insertNth_apply_same,zpow_zero,one_mul]
  simp only [Fin.insertNth_apply_succAbove]

#print axioms zeroPivotRoot_real
end KiwiLean.Speyer.Structure
