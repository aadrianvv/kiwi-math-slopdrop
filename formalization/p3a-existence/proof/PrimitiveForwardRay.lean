import BinomialFactorRay

namespace KiwiLean.P3a

theorem primitive_forward_ray {σ : Type*} [Fintype σ] (u : σ→₀ℕ) (hu : u≠0) :
    ∃ (v : σ→₀ℕ) (g : ℕ), 0<g ∧ v≠0 ∧ u=g • v ∧
      Finset.univ.gcd (fun i => v i)=1 := by
  classical
  let g := Finset.univ.gcd (fun i => u i)
  have gd (i : σ) : g∣u i := Finset.gcd_dvd (Finset.mem_univ _)
  have hg : 0<g := by
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hu
    exact Nat.pos_of_ne_zero (fun he => (Finsupp.mem_support_iff.mp hi)
      (by simpa [he] using gd i))
  let v : σ→₀ℕ := Finsupp.equivFunOnFinite.symm (fun i => u i / g)
  have hu' (i : σ) : u i=g*v i := by
    change u i = g*(Finsupp.equivFunOnFinite.symm (fun i => u i / g)) i
    rw [show (Finsupp.equivFunOnFinite.symm (fun i => u i / g) : σ→₀ℕ) i=u i/g from
      congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j : σ => u j / g)) i,mul_comm]
    exact (Nat.div_mul_cancel (gd i)).symm
  have he : u=g • v := by
    ext i
    simp only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id]
    exact hu' i
  have hv : v≠0 := by
    intro h
    exact hu (by rw [he,h,nsmul_zero])
  have H := congrArg (Finset.univ.gcd : (σ→ℕ)→ℕ) (funext hu')
  change g=Finset.univ.gcd (fun i => g*v i) at H
  rw [Finset.gcd_mul_left] at H
  simp only [normalize_eq] at H
  nth_rw 1 [←mul_one g] at H
  exact ⟨v,g,hg,hv,he,(Nat.eq_of_mul_eq_mul_left hg H).symm⟩

#print axioms primitive_forward_ray
end KiwiLean.P3a
