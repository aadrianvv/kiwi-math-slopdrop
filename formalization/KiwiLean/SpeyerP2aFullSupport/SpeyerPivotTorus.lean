module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotChartsCompatibility
public import KiwiLean.SpeyerP2aFullSupport.SpeyerFinkSpeyerReplay
public import KiwiLean.SpeyerP2aFullSupport.SpeyerLatticeProduct
public import KiwiLean.SpeyerP2aFullSupport.SpeyerLatticeTransport

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators MonoidAlgebra
variable {m n : ℕ}

def pivotTorusLeft (p : Fin (m+1)) (r : Fin (m+n+1)) (T : Fin (m+n+1) → ℝˣ) :
    Fin (m+1) → ℝˣ :=
  @Fin.insertNth m (fun _ => ℝˣ) p (T r) (fun i => T (r.succAbove (finSumFinEquiv (.inl i))))

def pivotTorusRight (q : Fin (n+1)) (r : Fin (m+n+1)) (T : Fin (m+n+1) → ℝˣ) :
    Fin (n+1) → ℝˣ :=
  @Fin.insertNth n (fun _ => ℝˣ) q (T r) (fun j => T (r.succAbove (finSumFinEquiv (.inr j))))

theorem pivotTorusLeft_inj (p : Fin (m+1)) (r : Fin (m+n+1)) (T : Fin (m+n+1) → ℝˣ)
    (hT : Function.Injective T) : Function.Injective (pivotTorusLeft p r T) := by
  intro i j H
  rcases eq_or_ne i p with hi | hi
  · subst i
    rcases eq_or_ne j p with rfl | hj
    · rfl
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [pivotTorusLeft,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] at H
      exact False.elim ((Fin.succAbove_ne _ _).symm (hT H))
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hi
    rcases eq_or_ne j p with rfl | hj
    · simp only [pivotTorusLeft,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] at H
      exact False.elim ((Fin.succAbove_ne _ _) (hT H))
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [pivotTorusLeft,Fin.insertNth_apply_succAbove] at H
      congr 1
      exact Sum.inl_injective (finSumFinEquiv.injective (Fin.succAbove_right_injective (hT H)))

theorem pivotTorusRight_inj (q : Fin (n+1)) (r : Fin (m+n+1)) (T : Fin (m+n+1) → ℝˣ)
    (hT : Function.Injective T) : Function.Injective (pivotTorusRight q r T) := by
  intro i j H
  rcases eq_or_ne i q with hi | hi
  · subst i
    rcases eq_or_ne j q with rfl | hj
    · rfl
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [pivotTorusRight,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] at H
      exact False.elim ((Fin.succAbove_ne _ _).symm (hT H))
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hi
    rcases eq_or_ne j q with rfl | hj
    · simp only [pivotTorusRight,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] at H
      exact False.elim ((Fin.succAbove_ne _ _) (hT H))
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [pivotTorusRight,Fin.insertNth_apply_succAbove] at H
      congr 1
      exact Sum.inr_injective (finSumFinEquiv.injective (Fin.succAbove_right_injective (hT H)))

theorem torusUnit_pivot_merge (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (T : Fin (m+n+1) → ℝˣ) (x : RootLattice m × RootLattice n) :
    torusUnit T (mergeRootEquiv p q r x) =
      torusUnit (pivotTorusLeft p r T) x.1 * torusUnit (pivotTorusRight q r T) x.2 := by
  change (∏ i, T i^(mergePivotChart p q r (x.1.toAdd,x.2.toAdd)).val i) =
    (∏ i, pivotTorusLeft p r T i^(x.1.toAdd.val i)) *
    (∏ i, pivotTorusRight q r T i^(x.2.toAdd.val i))
  rw [Fin.prod_univ_succAbove _ r,Fin.prod_univ_succAbove _ p,Fin.prod_univ_succAbove _ q]
  simp_rw [pivotTorusLeft,pivotTorusRight,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,
    mergePivot_at,mergePivot_off,zpow_add]
  conv_lhs =>
    rhs
    rw [←Equiv.prod_comp finSumFinEquiv,Fintype.prod_sum_type]
  simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  ac_rfl

#print axioms torusUnit_pivot_merge

noncomputable def mergedTorus (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (T : Fin (m+n+1) → ℝˣ) : ℚ[RootLattice m × RootLattice n] →+* ℝ :=
  (torusScalar T).comp (MonoidAlgebra.mapDomainRingHom ℚ (mergeRootEquiv p q r).toMonoidHom)

theorem mergedTorus_left (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (T : Fin (m+n+1) → ℝˣ) :
    (mergedTorus p q r T).comp latticeLeft = torusScalar (pivotTorusLeft p r T) := by
  apply RingHom.ext
  intro u
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add,hv,hw]
  | single x a =>
    change torusScalar T (MonoidAlgebra.mapDomain (mergeRootEquiv p q r).toMonoidHom
       (MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (MonoidAlgebra.single x a))) = _
    rw [MonoidAlgebra.mapDomain_single,MonoidAlgebra.mapDomain_single]
    simp only [torusScalar,MonoidAlgebra.liftNCRingHom_single]
    change (algebraMap ℚ ℝ) a * (torusUnit T (mergeRootEquiv p q r (x,1)) : ℝ) =
      (algebraMap ℚ ℝ) a * (torusUnit (pivotTorusLeft p r T) x : ℝ)
    rw [torusUnit_pivot_merge]
    simp

theorem mergedTorus_right (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (T : Fin (m+n+1) → ℝˣ) :
    (mergedTorus p q r T).comp latticeRight = torusScalar (pivotTorusRight q r T) := by
  apply RingHom.ext
  intro u
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add,hv,hw]
  | single x a =>
    change torusScalar T (MonoidAlgebra.mapDomain (mergeRootEquiv p q r).toMonoidHom
       (MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (MonoidAlgebra.single x a))) = _
    rw [MonoidAlgebra.mapDomain_single,MonoidAlgebra.mapDomain_single]
    simp only [torusScalar,MonoidAlgebra.liftNCRingHom_single]
    change (algebraMap ℚ ℝ) a * (torusUnit T (mergeRootEquiv p q r (1,x)) : ℝ) =
      (algebraMap ℚ ℝ) a * (torusUnit (pivotTorusRight q r T) x : ℝ)
    rw [torusUnit_pivot_merge]
    simp

theorem mergedTorus_unmerge (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (T : Fin (m+n+1) → ℝˣ) :
    (mergedTorus p q r T).comp (MonoidAlgebra.mapDomainRingHom ℚ (mergeRootEquiv p q r).symm.toMonoidHom)
      = torusScalar T := by
  rw [mergedTorus,RingHom.comp_assoc,←MonoidAlgebra.mapDomainRingHom_comp]
  have E : (mergeRootEquiv p q r).toMonoidHom.comp (mergeRootEquiv p q r).symm.toMonoidHom =
      MonoidHom.id (RootLattice (m+n)) := by apply MonoidHom.ext; intro x; exact (mergeRootEquiv p q r).apply_symm_apply x
  rw [E,MonoidAlgebra.mapDomainRingHom_id,RingHom.comp_id]

#print axioms mergedTorus_unmerge
end KiwiLean.Speyer.Structure
