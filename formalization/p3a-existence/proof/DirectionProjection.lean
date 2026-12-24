import PrimitiveForwardRay
import IsolatedRayDenominator
import Mathlib.Algebra.MonoidAlgebra.MapDomain

namespace KiwiLean.P3a
open scoped BigOperators Classical

/-- Cross-products with a fixed positive pivot put the quotient by a rational
direction into an integral coordinate lattice. -/
def directionProjection {σ : Type*} (u : σ→₀ℕ) (r : σ) : (σ→₀ℕ) →+ (σ→ℤ) where
  toFun a := fun i => (u r:ℤ)*a i-(u i:ℤ)*a r
  map_zero' := by funext i; simp
  map_add' a b := by funext i; simp only [Finsupp.add_apply,Nat.cast_add,Pi.add_apply]; ring

theorem directionProjection_apply {σ : Type*} (u a : σ→₀ℕ) (r i : σ) :
    directionProjection u r a i=(u r:ℤ)*a i-(u i:ℤ)*a r := rfl

noncomputable def directionProjectionRing {σ : Type*} (u : σ→₀ℕ) (r : σ) :
    MvPolynomial σ ℤ →+* AddMonoidAlgebra ℤ (σ→ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (directionProjection u r)

theorem directionProjectionRing_monomial {σ : Type*} (u a : σ→₀ℕ) (r : σ) (c : ℤ) :
    directionProjectionRing u r (MvPolynomial.monomial a c) =
      AddMonoidAlgebra.single (directionProjection u r a) c := by
  exact AddMonoidAlgebra.mapDomain_single

theorem directionProjectionRing_kills_binomial_iff {σ : Type*}
    (u a : σ→₀ℕ) (r : σ) :
    directionProjectionRing u r (1-MvPolynomial.monomial a 1)=0 ↔
      directionProjection u r a=0 := by
  rw [map_sub,map_one,directionProjectionRing_monomial,sub_eq_zero,AddMonoidAlgebra.one_def]
  constructor
  · intro h
    have H := congrArg (fun p : AddMonoidAlgebra ℤ (σ→ℤ) => p.coeff (directionProjection u r a)) h
    by_contra hn
    simp [AddMonoidAlgebra.coeff_single,hn] at H
  · intro h
    rw [h]

theorem directional_project_eq_iff_collinear {σ : Type*}
    (u a b : σ→₀ℕ) (r : σ) (hr : 0<u r) :
    directionProjection u r a=directionProjection u r b ↔
      ∀ i j,(u i:ℤ)*((a j:ℤ)-b j)=(u j:ℤ)*((a i:ℤ)-b i) := by
  constructor
  · intro h i j
    have hi := congrFun h i
    have hj := congrFun h j
    simp only [directionProjection_apply] at hi hj
    have ht : (u r:ℤ)*((u i:ℤ)*((a j:ℤ)-b j)) = (u r:ℤ)*((u j:ℤ)*((a i:ℤ)-b i)) := by
      linear_combination (u i:ℤ)*hj-(u j:ℤ)*hi
    exact mul_left_cancel₀ (by exact_mod_cast hr.ne') ht
  · intro h
    funext j
    simp only [directionProjection_apply]
    linarith only [h r j]

theorem directional_project_eq_iff_primitive_shift {σ : Type*} [Fintype σ]
    (u a b : σ→₀ℕ) (r : σ) (hr : 0<u r)
    (hu : Finset.univ.gcd (fun i => u i)=1) :
    directionProjection u r a=directionProjection u r b ↔
      (∃ k : ℕ,a=b+k • u) ∨ ∃ k : ℕ,b=a+k • u := by
  rw [directional_project_eq_iff_collinear u a b r hr]
  constructor
  · intro H
    have hu0 : u≠0 := by intro h; simp [h] at hr
    by_cases h : b r≤a r
    · have hba (i : σ) : b i≤a i := by
        have h0 : (0:ℤ)≤(u i:ℤ)*((a r:ℤ)-b r) := mul_nonneg (by positivity)
          (sub_nonneg.mpr (by exact_mod_cast h))
        rw [←H r i] at h0
        have hp : (0:ℤ)<u r := by exact_mod_cast hr
        have hh := nonneg_of_mul_nonneg_right h0 hp
        exact_mod_cast (sub_nonneg.mp hh)
      have hd (i j : σ) : u i*(a-b) j=u j*(a-b) i := by
        have hh := H i j
        have hc (p : σ) : (↑((a-b) p):ℤ)=(a p:ℤ)-b p := by simp [Finsupp.tsub_apply,Nat.cast_sub (hba p)]
        exact_mod_cast (by rw [hc i,hc j]; exact hh : (u i:ℤ)*(↑((a-b) j):ℤ)=(u j:ℤ)*(↑((a-b) i):ℤ))
      obtain ⟨k,hk⟩ := ray_primitive_multiple u (a-b) hu0 hu hd
      exact Or.inl ⟨k,by rw [←hk,add_tsub_cancel_of_le (Finsupp.le_def.mpr hba)]⟩
    · have hab (i : σ) : a i≤b i := by
        have h0 : (0:ℤ)≤(u i:ℤ)*((b r:ℤ)-a r) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast le_of_not_ge h))
        have hh : (u r:ℤ)*((b i:ℤ)-a i) = (u i:ℤ)*((b r:ℤ)-a r) := by linarith only [H r i]
        rw [←hh] at h0
        have hp : (0:ℤ)<u r := by exact_mod_cast hr
        exact_mod_cast (sub_nonneg.mp (nonneg_of_mul_nonneg_right h0 hp))
      have hd (i j : σ) : u i*(b-a) j=u j*(b-a) i := by
        have hh := H i j
        have hc (p : σ) : (↑((b-a) p):ℤ)=(b p:ℤ)-a p := by simp [Finsupp.tsub_apply,Nat.cast_sub (hab p)]
        exact_mod_cast (by rw [hc i,hc j]; linarith only [hh] :
          (u i:ℤ)*(↑((b-a) j):ℤ)=(u j:ℤ)*(↑((b-a) i):ℤ))
      obtain ⟨k,hk⟩ := ray_primitive_multiple u (b-a) hu0 hu hd
      exact Or.inr ⟨k,by rw [←hk,add_tsub_cancel_of_le (Finsupp.le_def.mpr hab)]⟩
  · rintro (⟨k,rfl⟩ | ⟨k,rfl⟩) i j <;>
      simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_id] <;> ring

#print axioms directional_project_eq_iff_primitive_shift
end KiwiLean.P3a
