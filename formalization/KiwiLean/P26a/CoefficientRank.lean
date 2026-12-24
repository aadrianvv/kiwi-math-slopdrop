module

public import KiwiLean.P26a.ParameterPivots

public section

/-!
# Lifting a spanning set of homogeneous polynomials

Form the rectangular matrix of degree-k coefficients. If its columns
span after any specialization, some finite collection already spans.
The same minors argument lifts the spanning property to every
injective specialization.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Lift

noncomputable section

open MvPolynomial Module Matrix

variable {V R K L I J : Type*} [CommRing R] [Field K] [Field L]

theorem lift_columns [Fintype I] (f : R →+* K) (g : R →+* L)
    (inj : Function.Injective g) (A : J → I → R)
    (full : Submodule.span K (Set.range fun j => f ∘ A j) = ⊤) :
    Submodule.span L (Set.range fun j => g ∘ A j) = ⊤ := by
  classical
  obtain ⟨ι,e,_,span,lin⟩ := exists_linearIndependent' K (fun j => f ∘ A j)
  let _ := lin.finite
  let _ := Fintype.ofFinite ι
  let M : Matrix I ι R := .of fun i t => A (e t) i
  have rank : (M.map f).rank = Fintype.card I := by
    rw [Matrix.rank,range_mulVecLin]
    change finrank K (Submodule.span K (Set.range ((fun j => f ∘ A j) ∘ e))) = _
    rw [span,full,finrank_top,finrank_fintype_fun_eq_card]
  have high := RankTransfer.rank_le M f g inj
  rw [rank] at high
  have top : (M.map g).mulVecLin.range = ⊤ := LinearMap.range_eq_top.mpr
    (mulVec_surjective_iff_rank_eq_card.mpr (le_antisymm (M.map g).rank_le_card_height high))
  rw [range_mulVecLin] at top
  apply top_unique
  rw [← top]
  exact Submodule.span_mono fun _ ⟨t,ht⟩ => ⟨e t,ht⟩

abbrev Powers (V : Type*) (k : ℕ) := {m : V →₀ ℕ // m.degree = k}

@[expose] def coords (V K : Type*) [Field K] (k : ℕ) :
    MvPolynomial V K →ₗ[K] (Powers V k → K) :=
  LinearMap.pi fun m => lcoeff K m.val

theorem coords_full [Finite V] (k : ℕ) :
    (homogeneousSubmodule V K k).map (coords V K k) = ⊤ := by
  classical
  let _ : Finite (Powers V k) := Finsupp.finite_of_degree_eq k
  let _ := Fintype.ofFinite (Powers V k)
  apply top_unique
  intro x _
  refine ⟨∑ m, monomial m.val (x m),?_,?_⟩
  · exact (mem_homogeneousSubmodule _ _).mpr (IsHomogeneous.sum _ _ _
      fun m _ => isHomogeneous_monomial _ m.property)
  · funext m
    change (∑ n, monomial n.val (x n)).coeff m.val = x m
    rw [coeff_sum,Finset.sum_eq_single m]
    · rw [coeff_monomial,ite_eq_left rfl]
    · intro n _ ne
      rw [coeff_monomial,ite_eq_right (fun h => ne (Subtype.ext h))]
    · simp

theorem lift_span [Finite V] (f : R →+* K) (g : R →+* L)
    (inj : Function.Injective g) (k : ℕ) (B : J → MvPolynomial V R)
    (full : homogeneousSubmodule V K k ≤
      Submodule.span K (Set.range fun j => MvPolynomial.map f (B j))) :
    homogeneousSubmodule V L k ≤
      (Submodule.span L (Set.range fun j => MvPolynomial.map g (B j))).map
        (homogeneousComponent k) := by
  classical
  let _ : Finite (Powers V k) := Finsupp.finite_of_degree_eq k
  let _ := Fintype.ofFinite (Powers V k)
  let A (j : J) (i : Powers V k) := (B j).coeff i.val
  have low := Submodule.map_mono (f := coords V K k) full
  rw [coords_full,Submodule.map_span,← Set.range_comp] at low
  have high := lift_columns f g inj A (by apply top_unique; exact low)
  have H : (Submodule.span L (Set.range fun j => MvPolynomial.map g (B j))).map
      (coords V L k) = ⊤ := by
    rw [Submodule.map_span,← Set.range_comp]
    exact high
  intro p hp
  obtain ⟨q,hq,eq⟩ := show coords V L k p ∈ _ from H.ge (Submodule.mem_top)
  refine ⟨q,hq,?_⟩
  ext m
  rw [coeff_homogeneousComponent]
  by_cases hm : m.degree = k
  · rw [ite_eq_left hm]
    exact congrFun eq ⟨m,hm⟩
  · rw [ite_eq_right hm,((mem_homogeneousSubmodule _ _).mp hp).coeff_eq_zero hm]

#print axioms lift_span

end

end KiwiLean.P26a.FaceRing.Lift
