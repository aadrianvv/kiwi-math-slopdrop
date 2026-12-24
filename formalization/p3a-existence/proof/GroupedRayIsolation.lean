import GroupedRaySeriesNormalForm
import GroupedRayClearIdentity
import DirectionFractionReduce
import ReducedDirectionalDenominator
import DistinctDirectionCoprime
import ValuationPolynomialMass

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

theorem primitive_directions_ne_nonparallel {σ : Type*} [Fintype σ]
    (u v : σ→₀ℕ) (hu : u≠0) (hgu : Finset.univ.gcd (fun i => u i)=1)
    (hgv : Finset.univ.gcd (fun i => v i)=1) (hne : u≠v) :
    ∃ i j,u i*v j≠u j*v i := by
  by_contra! h
  obtain ⟨k,hk⟩ := ray_primitive_multiple u v hu hgu h
  have H := hgv
  rw [hk] at H
  simp only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,Finset.gcd_mul_left,normalize_eq,hgu,mul_one] at H
  exact hne (by simp [hk,H])

theorem directionProjection_weight_nonzero {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : Finset ℕ) (w : ι→ℕ) (u : S→₀ℕ) (r : S) :
    directionProjectionRing u r (weightMvPolynomial S w)≠0 := by
  classical
  let i : ι := Classical.choice inferInstance
  let q := directionProjection u r (valuationMonomial S (w i))
  intro h
  have H := congrArg (fun p : AddMonoidAlgebra ℤ (S→ℤ) => p.coeff q) h
  simp only [weightMvPolynomial,map_sum,directionProjectionRing_monomial,
    AddMonoidAlgebra.coeff_sum,AddMonoidAlgebra.coeff_single,AddMonoidAlgebra.coeff_zero] at H
  have hpos : (0:ℤ)<∑ j, Finsupp.single (directionProjection u r (valuationMonomial S (w j))) 1 q := by
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
    · simp only [Finsupp.single_apply]
      split <;> omega
    · simp [q]
  exact hpos.ne' (by simpa only [Finsupp.finsetSum_apply,Finsupp.zero_apply] using H)

theorem step_direction_ne_nonparallel {σ : Type*} (u v : σ→₀ℕ) (m : ℕ)
    (hm : 0<m) (i j : σ) (h : u i*v j≠u j*v i) :
    (m • u) i*(m • v) j≠(m • u) j*(m • v) i := by
  simp only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id]
  have H (a b : ℕ) : m*a*(m*b)=m*m*(a*b) := by ring
  rw [H,H]
  exact fun he => h (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm hm) he)

theorem direction_projection_other_binomial {σ : Type*} [Fintype σ]
    (u v : σ→₀ℕ) (r : σ) (hr : 0<u r) (m : ℕ) (hm : 0<m)
    (hu : u≠0) (hgu : Finset.univ.gcd (fun i => u i)=1)
    (hgv : Finset.univ.gcd (fun i => v i)=1) (hne : u≠v) :
    directionProjectionRing u r (rayBinomial (m • v))≠0 := by
  rw [ne_eq,rayBinomial,directionProjectionRing_kills_binomial_iff]
  intro h
  have hh : directionProjection u r (m • v)=directionProjection u r 0 := by simpa using h
  obtain ⟨i,j,hij⟩ := primitive_directions_ne_nonparallel u v hu hgu hgv hne
  have H := (directional_project_eq_iff_collinear u (m • v) 0 r hr).mp hh i j
  simp only [Finsupp.zero_apply,Nat.cast_zero,sub_zero,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,Nat.cast_mul] at H
  have hp : (m:ℤ)≠0 := by exact_mod_cast hm.ne'
  have hh : (m:ℤ)*((u i:ℤ)*v j)=(m:ℤ)*((u j:ℤ)*v i) := by linear_combination H
  exact hij (by exact_mod_cast mul_left_cancel₀ hp hh)

#print axioms directionProjection_weight_nonzero
#print axioms direction_projection_other_binomial
end KiwiLean.P3a
