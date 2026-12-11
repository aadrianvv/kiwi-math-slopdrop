module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerRawLinear

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped BigOperators Polynomial Classical

theorem two_point_list {E : Type*} (f : Fin 2 → E) : List.ofFn f = [f 0,f 1] := by
  rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  rfl

theorem eRank_of_two_point {E : Type*} (M : Matroid E) (u v : E)
    (hG : M.E={u,v}) (hu : M.IsNonloop u) (hv : ¬M.IsColoop v) (hne : u≠v) :
    M.eRank = 1 := by
  have H : v ∈ M.closure (M.E \ {v}) := by
    have vG : v∈M.E := by simp [hG]
    exact not_not.mp ((not_iff_not.mpr (M.isColoop_iff_notMem_closure_compl vG)).mp hv)
  have hU : M.E \ {v} = {u} := by
    rw [hG]
    ext x
    simp [hne]
  rw [hU] at H
  rw [eRank_def,hG,show ({u,v} : Set E)=insert v {u} by ext x; simp [or_comm],
    ←M.eRk_closure_eq (insert v {u}), M.closure_insert_eq_of_mem_closure H,M.eRk_closure_eq,hu.eRk_eq]

theorem range_two_point {E : Type*} (f : Fin 2 → E) : Set.range f = {f 0,f 1} := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · intro hx
    rcases (show x=f 0 ∨ x=f 1 by simpa using hx) with rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

theorem rawLinear_two_nontrivial {E : Type*} (M : Matroid E) (f : Fin 2 → E)
    (hf : Function.Injective f) (hF : Set.range f=M.E) (z : Fin 2 → ℝ) (hz : Function.Injective z)
    (hN : ∀ i, M.IsNonloop (f i)) (hC : ∀ i, ¬M.IsColoop (f i)) :
    rawLinearBy M f z = 1 := by
  have hR : M.eRank=1 := eRank_of_two_point M _ _ (hF.symm.trans (range_two_point f))
    (hN 0) (hC 1) (hf.ne (by decide))
  simp only [rawLinearBy,hR,ENat.toNat_one,one_ne_zero,ite_false,Nat.sub_self]
  have H (s : FixedOrder 2) :
      localLinear M (List.ofFn (f ∘ s)) (z ∘ s) 0 = z (s 1)/(z (s 1)-z (s 0)) := by
    let u := f (s 0)
    let v := f (s 1)
    have G : M.E = {u,v} := by
      have Eq : Set.range (f ∘ s) = Set.range f := (Equiv.surjective s).range_comp f
      exact hF.symm.trans (Eq.symm.trans (range_two_point (f ∘ s)))
    have P₀ : {x : E | x∈([u,v] : List E).take 0} = ∅ := by ext x; simp
    have P₁ : {x : E | x∈([u,v] : List E).take 1} = {u} := by ext x; simp
    have P₂ : {x : E | x∈([u,v] : List E).take 2} = {u,v} := by ext x; simp
    have j0 : rankJump M [u,v] 0 = true := by
      unfold rankJump
      rw [P₀,P₁,M.eRk_empty,(hN (s 0)).eRk_eq]
      decide
    have j1 : rankJump M [u,v] 1 = false := by
      unfold rankJump
      rw [P₁,P₂,(hN (s 0)).eRk_eq,←G,eRk_ground,hR]
      decide
    change localLinear M (List.ofFn (f ∘ s)) (z ∘ s) 0 = _
    rw [two_point_list]
    change localLinear M [u,v] (z ∘ s) 0 = _
    simp [localLinear,linearNumerator,basisFactor,quotientProduct,
      Fin.prod_univ_two,j0,j1,adjacentDenom,Function.comp_apply]
  simp_rw [H]
  rw [two_orders,Finset.sum_insert,Finset.sum_singleton]
  · have s01 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := by simp
    have s10 : (Equiv.swap (0 : Fin 2) 1) 1 = 0 := by simp
    simp only [Equiv.refl_apply,s01,s10]
    have H₀ : z 0-z 1≠0 := sub_ne_zero.mpr (hz.ne (by decide))
    have H₁ : z 1-z 0≠0 := sub_ne_zero.mpr (hz.ne (by decide))
    field_simp [H₀,H₁]
    ring
  · simp only [Finset.mem_singleton]
    intro H
    have E := congrArg (fun s : FixedOrder 2 => s 0) H
    simp at E

#print axioms rawLinear_two_nontrivial
end KiwiLean.Speyer.Structure
