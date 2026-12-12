import PrimitiveForwardRay
import Mathlib.Tactic

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem primitive_normalized_direction_injective {σ : Type*} [Fintype σ]
    (u v : σ→₀ℕ) (r : σ) (hur : 0 < u r) (hvr : 0 < v r)
    (hu : Finset.univ.gcd (fun i => u i) = 1)
    (hv : Finset.univ.gcd (fun i => v i) = 1)
    (he : (fun i => (u i:ℚ)/(u r)) = (fun i => (v i:ℚ)/(v r))) : u=v := by
  have hn : u ≠ 0 := by intro h; simp [h] at hur
  have huR : (u r:ℚ) ≠ 0 := by exact_mod_cast hur.ne'
  have hvR : (v r:ℚ) ≠ 0 := by exact_mod_cast hvr.ne'
  have hcross (i : σ) := (div_eq_div_iff huR hvR).mp (congrFun he i)
  have hc (i j : σ) : u i*v j = u j*v i := by
    have H : (v r:ℚ) * ((u i:ℚ)*v j-(u j:ℚ)*v i) = 0 := by
      linear_combination (v j:ℚ) * hcross i - (v i:ℚ) * hcross j
    have H' := (mul_eq_zero.mp H).resolve_left hvR
    exact_mod_cast (sub_eq_zero.mp H')
  obtain ⟨k,hk⟩ := ray_primitive_multiple u v hn hu hc
  have hkv (i : σ) : v i = k * u i := by
    rw [hk]
    simp only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id]
  have h1 : k = 1 := by
    simp_rw [hkv] at hv
    rw [Finset.gcd_mul_left,hu,mul_one] at hv
    simpa using hv
  simpa [h1] using hk.symm

#print axioms primitive_normalized_direction_injective
end KiwiLean.P3a
