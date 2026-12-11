module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerActualLeaf

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators Classical MonoidAlgebra
variable {n : ℕ} {K : Type*} [Field K]

noncomputable def torusUnit (T : Fin (n+1) → Kˣ) : RootLattice n →* Kˣ where
  toFun x := ∏ i : Fin (n+1), (T i)^(x.toAdd.val i)
  map_one' := by
    change (∏ i : Fin (n+1),T i^(0 : ℤ)) = 1
    simp
  map_mul' x y := by
    change (∏ i : Fin (n+1),T i^(x.toAdd.val i+y.toAdd.val i)) = _
    simp only [zpow_add,Finset.prod_mul_distrib]

theorem torusSingleEval (T : Fin (n+1) → Kˣ) (i : Fin (n+1)) :
    (∏ k : Fin (n+1), T k ^ Pi.single (M:=fun _ : Fin (n+1) => ℤ) i 1 k) = T i := by
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zpow_zero]

theorem torusUnit_root (T : Fin (n+1) → Kˣ) (i j : Fin (n+1)) :
    torusUnit T (latticeRoot i j) = T j / T i := by
  change (∏ k : Fin (n+1), T k ^
    (Pi.single (M:=fun _ : Fin (n+1) => ℤ) j 1 k-Pi.single (M:=fun _ : Fin (n+1) => ℤ) i 1 k)) = _
  rw [show (∏ k : Fin (n+1), T k ^
      (Pi.single (M:=fun _ : Fin (n+1) => ℤ) j 1 k-Pi.single (M:=fun _ : Fin (n+1) => ℤ) i 1 k)) =
    (∏ k : Fin (n+1), T k ^ Pi.single (M:=fun _ : Fin (n+1) => ℤ) j 1 k) /
    ∏ k : Fin (n+1), T k ^ Pi.single (M:=fun _ : Fin (n+1) => ℤ) i 1 k by
      simp only [zpow_sub,div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_inv_distrib],torusSingleEval,torusSingleEval]

variable [Algebra ℚ K]

noncomputable def torusScalar (T : Fin (n+1) → Kˣ) : ℚ[RootLattice n] →+* K :=
  MonoidAlgebra.liftNCRingHom (algebraMap ℚ K) ((Units.coeHom K).comp (torusUnit T))
    (fun _ _ => Commute.all _ _)

theorem torusScalar_root (T : Fin (n+1) → Kˣ) (i j : Fin (n+1)) :
    torusScalar T (characterG (latticeRoot i j)) = (T j : K)/(T i : K) := by
  rw [torusScalar,characterG,MonoidAlgebra.liftNCRingHom_single]
  change algebraMap ℚ K 1 * (torusUnit T (latticeRoot i j) : K) = _
  rw [map_one,one_mul,torusUnit_root,Units.val_div_eq_div_val]

theorem torusScalar_root_ne (T : Fin (n+1) → Kˣ) (hT : Function.Injective T)
    (i j : Fin (n+1)) (h : i ≠ j) : torusScalar T (rootDifference (latticeRoot i j)) ≠ 0 := by
  intro hn
  rw [rootDifference,map_sub,map_one,torusScalar_root,sub_eq_zero] at hn
  have H := (eq_div_iff (T i).ne_zero).mp hn
  rw [one_mul] at H
  exact h (hT (Units.ext H))

theorem orderedHilbert_torus (T : Fin (n+1) → Kˣ) (s : FinOrder (n+1)) :
    orderedHilbert (torusScalar T) s =
    (∏ k : Fin n, (1 - (T (s k.succ) : K)/(T (s k.castSucc) : K)))⁻¹ := by
  simp only [orderedHilbert,rootDifference,map_sub,map_one,torusScalar_root]

#print axioms orderedHilbert_torus
end KiwiLean.Speyer.Structure
