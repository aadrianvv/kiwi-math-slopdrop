import OrthantMassPolynomialMultiplier

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

theorem polynomial_eval_one_as_sum {σ : Type*} (P : MvPolynomial σ ℤ) :
    MvPolynomial.eval (fun _ => (1:ℤ)) P=∑ a∈P.support,P.coeff a := by
  calc
    _ = MvPolynomial.eval (fun _ => (1:ℤ)) (∑ a∈P.support,MvPolynomial.monomial a (P.coeff a)) :=
      congrArg _ (MvPolynomial.as_sum P)
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp [MvPolynomial.eval_monomial,Finsupp.prod]

theorem directional_orthant_tail_reduced_denominator {σ : Type*} [Fintype σ]
    (u : σ→₀ℕ) (r : σ) (hr : 0<u r) (hu : u≠0)
    (hgu : Finset.univ.gcd (fun i => u i)=1) (m : ℕ) (hm : 0<m)
    (P d n : MvPolynomial σ ℤ) (G : MvPowerSeries σ ℤ)
    (hP : directionProjectionRing u r P=0)
    (hG : G=∑ a∈P.support,weightedEulerRay a (m • u) (P.coeff a))
    (hD : (d:MvPowerSeries σ ℤ)*G=n) (hd : d∣rayGeometricPoly u m)
    (hnz : MvPolynomial.eval (fun _ => (1:ℤ)) d≠0) (x : σ→ℕ) :
    ∃ Z : ℤ, directionalOrthantTail m u P x =
        (Z:ℚ)/(MvPolynomial.eval (fun _ => (1:ℤ)) d:ℚ) := by
  classical
  let v : σ→ℕ := ⇑(m • u)
  let x₀ := orthantZeroMask v x
  let T (y : σ→ℕ) := directionalOrthantTail m u P y
  let p := latticeGrade v
  have hp : 0<p := by
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨r,Finset.mem_univ _,by simpa only [v,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id] using Nat.mul_pos hm hr⟩
  have hT (y : σ→ℕ) : StableBlockAverage p (orthantGradeSum (latticeCoeff G) y) (T y) :=
    directional_orthant_packet_average u r hr m hm P hP G hG y
  have hDv : d∣rayBinomial (m • u) := by
    rw [rayBinomial_factor_geometric]
    exact dvd_mul_of_dvd_left hd _
  have hx (a : σ→₀ℕ) (ha : a∈d.support) : x₀-(⇑a)=x₀ := by
    obtain ⟨k,rfl⟩ := primitive_direction_binomial_divisor_support u hu hgu m hm d hDv a ha
    funext j
    change x₀ j-k*u j=x₀ j
    by_cases H : u j=0
    · simp [H]
    · have hV : v j≠0 := Nat.mul_ne_zero hm.ne' H
      simp [x₀,orthantZeroMask,hV]
  have h := orthant_mass_polynomial_multiplies d n G hD p hp T hT x₀
  have hsum : (∑ a∈d.support,(d.coeff a:ℚ)*T (x₀-(⇑a)))=
      (MvPolynomial.eval (fun _ => (1:ℤ)) d:ℚ)*T x₀ := by
    rw [polynomial_eval_one_as_sum,Int.cast_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a ha => by rw [hx a ha])
  rw [hsum] at h
  obtain ⟨Z,hZ⟩ := directional_tail_integer_drop P.support (fun a => (⇑a)) v x P.coeff hp
  change T x=T x₀-Z at hZ
  let D := MvPolynomial.eval (fun _ => (1:ℤ)) d
  refine ⟨polynomialOrthantTail x₀ n-Z*D,?_⟩
  change T x = _
  rw [hZ]
  have hN : (D:ℚ)≠0 := by exact_mod_cast hnz
  push_cast
  field_simp [hN]
  linarith only [h]

#print axioms directional_orthant_tail_reduced_denominator
end KiwiLean.P3a
