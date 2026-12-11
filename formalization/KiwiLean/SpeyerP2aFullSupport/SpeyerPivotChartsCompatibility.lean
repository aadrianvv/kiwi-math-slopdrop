module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotCharts

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators
variable {R : Type*} [AddCommGroup R] {m n : ℕ}

theorem mergePivot_at (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (x : ZeroSumVec m R × ZeroSumVec n R) :
    (mergePivotChart p q r x).val r = x.1.val p+x.2.val q := by
  exact @Fin.insertNth_apply_same (m+n) (fun _ => R) r _ _

theorem mergePivot_off (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (x : ZeroSumVec m R × ZeroSumVec n R) (i : Fin (m+n)) :
    (mergePivotChart p q r x).val (r.succAbove i) =
      Sum.elim (fun j => x.1.val (p.succAbove j)) (fun j => x.2.val (q.succAbove j))
        (finSumFinEquiv.symm i) := by
  exact @Fin.insertNth_apply_succAbove (m+n) (fun _ => R) r _ _ i

def mergeRootEquiv (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1)) :
    RootLattice m × RootLattice n ≃* RootLattice (m+n) where
  toFun x := Multiplicative.ofAdd (mergePivotChart p q r (x.1.toAdd,x.2.toAdd))
  invFun x := (Multiplicative.ofAdd ((mergePivotChart p q r).symm x.toAdd).1,
    Multiplicative.ofAdd ((mergePivotChart p q r).symm x.toAdd).2)
  left_inv x := by
    have H := (mergePivotChart (R:=ℤ) p q r).symm_apply_apply (x.1.toAdd,x.2.toAdd)
    exact Prod.ext (congrArg Prod.fst H) (congrArg Prod.snd H)
  right_inv x := (mergePivotChart p q r).apply_symm_apply x.toAdd
  map_mul' x y := (mergePivotChart p q r).map_add (x.1.toAdd,x.2.toAdd) (y.1.toAdd,y.2.toAdd)

def mergeRealLin (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1)) :
    RealZeroSum m × RealZeroSum n →ₗ[ℝ] RealZeroSum (m+n) where
  toFun x := let w := mergePivotChart (R:=ℝ) p q r (⟨x.1.val,x.1.property⟩,⟨x.2.val,x.2.property⟩)
    ⟨w.val,w.property⟩
  map_add' x y := by
    apply Subtype.ext
    have H := (mergePivotChart (R:=ℝ) p q r).map_add
      (⟨x.1.val,x.1.property⟩,⟨x.2.val,x.2.property⟩) (⟨y.1.val,y.1.property⟩,⟨y.2.val,y.2.property⟩)
    exact congrArg Subtype.val H
  map_smul' c x := by
    apply Subtype.ext; funext i
    let a : ZeroSumVec m ℝ := ⟨x.1.val,x.1.property⟩
    let b : ZeroSumVec n ℝ := ⟨x.2.val,x.2.property⟩
    let a' : ZeroSumVec m ℝ := ⟨(c • x.1).val,(c • x.1).property⟩
    let b' : ZeroSumVec n ℝ := ⟨(c • x.2).val,(c • x.2).property⟩
    change (mergePivotChart p q r (a',b')).val i = c*(mergePivotChart p q r (a,b)).val i
    rcases eq_or_ne i r with rfl | hi
    · rw [mergePivot_at,mergePivot_at]
      change c*x.1.val p+c*x.2.val q = c*(x.1.val p+x.2.val q)
      ring
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
      rw [mergePivot_off,mergePivot_off]
      cases finSumFinEquiv.symm j <;> rfl

theorem mergeRealLin_injective (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1)) :
    Function.Injective (mergeRealLin p q r) := by
  intro x y H
  have E := (mergePivotChart (R:=ℝ) p q r).injective
    (Subtype.ext (congrArg Subtype.val H))
  exact Prod.ext (Subtype.ext (congrArg (fun u => u.1.val) E)) (Subtype.ext (congrArg (fun u => u.2.val) E))

theorem merge_root_real_comm (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (x : RootLattice m × RootLattice n) :
    rootEmbed (m+n) (Additive.ofMul (mergeRootEquiv p q r x)) =
      mergeRealLin p q r (rootEmbed m (Additive.ofMul x.1),rootEmbed n (Additive.ofMul x.2)) := by
  apply Subtype.ext; funext i
  let a := rootEmbed m (Additive.ofMul x.1)
  let b := rootEmbed n (Additive.ofMul x.2)
  change (((mergePivotChart p q r (x.1.toAdd,x.2.toAdd)).val i : ℤ):ℝ) =
    (mergePivotChart p q r (⟨a.val,a.property⟩,⟨b.val,b.property⟩)).val i
  rcases eq_or_ne i r with rfl | hi
  · rw [mergePivot_at,mergePivot_at,Int.cast_add]
    rfl
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hi
    rw [mergePivot_off,mergePivot_off]
    cases finSumFinEquiv.symm i <;> rfl

#print axioms merge_root_real_comm
end KiwiLean.Speyer.Structure
