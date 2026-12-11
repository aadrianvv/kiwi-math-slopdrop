module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedRowChart

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {n : ℕ}

noncomputable def dotFunctional (x : RealZeroSum n) : RealZeroSum n →ₗ[ℝ] ℝ where
  toFun y := ∑ i, x.val i * y.val i
  map_add' y z := by
    change (∑ i, x.val i * (y.val i+z.val i)) = _
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' t y := by
    change ∑ i, x.val i * (t*y.val i) = t * ∑ i, x.val i*y.val i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

noncomputable def dotPair : RealZeroSum n →ₗ[ℝ] (RealZeroSum n →ₗ[ℝ] ℝ) where
  toFun := dotFunctional
  map_add' x y := by
    ext z
    change (∑ i, (x.val i+y.val i)*z.val i) = (∑ i, x.val i*z.val i) + ∑ i,y.val i*z.val i
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' t y := by
    ext z
    change (∑ i, (t*y.val i)*z.val i) = t * ∑ i, y.val i*z.val i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem dotPair_comm (x y : RealZeroSum n) : dotPair x y = dotPair y x := by
  change (∑ i, x.val i*y.val i) = ∑ i, y.val i*x.val i
  simp only [mul_comm]

theorem dotPair_inj : Function.Injective (dotPair (n:=n)) := by
  intro x y he
  let d := x-y
  have K : dotPair d = 0 := by
    change dotPair (x-y)=0
    rw [map_sub,he,sub_self]
  have H : dotPair d d = 0 := by rw [K,LinearMap.zero_apply]
  change ∑ i, d.val i * d.val i = 0 at H
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (d.val i))).mp H
  have Z : d = 0 := by
    apply Subtype.ext
    funext j
    exact mul_self_eq_zero.mp (z j (Finset.mem_univ _))
  exact sub_eq_zero.mp Z

theorem dotPair_root (i j : Fin (n+1)) :
    dotPair (rootVector i j) = diffRow j i := by
  ext x
  change (∑ k, (Pi.single (M:=fun _ : Fin (n+1) => ℝ) j 1 k -
                  Pi.single (M:=fun _ : Fin (n+1) => ℝ) i 1 k)*x.val k) = x.val j-x.val i
  simp [sub_mul,Finset.sum_sub_distrib,Pi.single_apply,ite_mul]

theorem orderRow_independent (s : FinOrder (n+1)) : LinearIndependent ℝ (orderRow s) := by
  let basis : Module.Basis (Fin n) ℝ (RealZeroSum n) := (Pi.basisFun ℝ (Fin n)).map (realPrefixChart s).symm
  have H (i : Fin n) : orderRow s i = -(dotPair (basis i)) := by
    have B : basis i = rootVector (s i.castSucc) (s i.succ) := by
      apply (realPrefixChart s).injective
      rw [show basis i = (realPrefixChart s).symm ((Pi.basisFun ℝ (Fin n)) i) by rfl]
      rw [LinearEquiv.apply_symm_apply,Pi.basisFun_apply]
      exact (prefixChart_adjacent (K:=ℝ) s i).symm
    rw [B,dotPair_root]
    ext x
    change x.val (s i.castSucc)-x.val (s i.succ) = -(x.val (s i.succ)-x.val (s i.castSucc))
    ring
  rw [funext H]
  exact (basis.linearIndependent.map' dotPair (LinearMap.ker_eq_bot.mpr dotPair_inj)).neg

#print axioms orderRow_independent
end KiwiLean.Speyer.Structure.Cells
