import SingleDirectionDenominators

namespace KiwiLean.P3a
open ArithmeticFunction MvPowerSeries
open scoped BigOperators Classical
set_option maxHeartbeats 1600000

/-- All other directional fractions are polynomials, so a single forward
binomial clears the entire valuation Euler series. -/
theorem one_direction_clears_euler_series {σ : Type*}
    (U : Finset (σ→₀ℕ)) (u : σ→₀ℕ) (hu : u∈U) (m : ℕ)
    (E : MvPowerSeries σ ℤ) (E₀ : MvPolynomial σ ℤ)
    (D Q : (σ→₀ℕ) → MvPolynomial σ ℤ) (G : (σ→₀ℕ) → MvPowerSeries σ ℤ)
    (hE : E=(E₀:MvPowerSeries σ ℤ)+∑ v∈U,G v)
    (hDen : ∀ v∈U,(D v:MvPowerSeries σ ℤ)*G v=Q v)
    (hDu : D u∣rayGeometricPoly u m)
    (hD1 : ∀ v∈U, v≠u → D v=1) :
    ∃ C : MvPolynomial σ ℤ, (rayBinomial (m • u):MvPowerSeries σ ℤ)*E=C := by
  classical
  let A := E₀+(∑ v∈U.erase u,Q v)
  have he : E = (A:MvPowerSeries σ ℤ)+G u := by
    rw [hE,←Finset.sum_erase_add _ _ hu]
    simp only [A,MvPolynomial.coe_add,add_assoc]
    congr 2
    change (∑ v∈U.erase u,G v) = (MvPolynomial.coeToMvPowerSeries.ringHom :
      MvPolynomial σ ℤ →+* MvPowerSeries σ ℤ) (∑ v∈U.erase u,Q v)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro v hv
    have H := hDen v (Finset.mem_of_mem_erase hv)
    rw [hD1 v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv),
      MvPolynomial.coe_one,one_mul] at H
    exact H
  obtain ⟨K,hK⟩ := hDu
  have hc : rayBinomial (m • u) = (K * rayBinomial u) * D u := by
    rw [rayBinomial_factor_geometric,hK]
    ring
  refine ⟨rayBinomial (m • u) * A + (K * rayBinomial u) * Q u,?_⟩
  rw [he,mul_add]
  simp only [MvPolynomial.coe_add,MvPolynomial.coe_mul]
  congr 1
  rw [hc]
  simp only [MvPolynomial.coe_mul,mul_assoc]
  rw [hDen u hu]

theorem normalized_counts_Euler_ratio_clears {ι : Type*} [Fintype ι]
    (hd : 1 < Fintype.card ι) (w : ι→ℕ) (hw : ∀ i, 0<w i)
    (A : Set ℕ) (hA : 0∈A) (N c : ℕ) (hc : 0<c)
    (hcount : ∀ n≥N,repCount w A n=c) :
    ∃ (B : PowerSeries ℤ) (hB : PowerSeries.constantCoeff B=1) (U₀ : Polynomial ℤ)
      (S : Finset ℕ) (u : S→₀ℕ) (m : ℕ) (C Q : MvPolynomial S ℤ) (k : ι→ℕ),
      U₀.coeff 0=1 ∧ characteristicSeries A = (U₀ : PowerSeries ℤ)*B ∧
      (∀ p∈S,p.Prime) ∧ u≠0 ∧ (Finset.univ.gcd (fun p => u p)=1) ∧ 0<m ∧
      (∀ n, ¬n.primeFactors⊆S → integralEulerExponent (formalUnitOfSeries B hB) n=0) ∧
      (∃ i, k i=0) ∧ (∀ i, valuationMonomial S (w i)=k i • u) ∧
      1 < valuationProduct S (⇑u) ∧ (∀ i,w i=valuationProduct S (⇑u)^k i) ∧
      (weightMvPolynomial S w : MvPowerSeries S ℤ)*
          eulerMvSeries S (integralEulerExponent (formalUnitOfSeries B hB))=Q ∧
      (rayBinomial (m • u):MvPowerSeries S ℤ) *
        eulerMvSeries S (integralEulerExponent (formalUnitOfSeries B hB))=C := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_one.trans hd)
  obtain ⟨B,hB,U₀,S,Q,E₀,U,m,G,P,D,J,hU0,hAB,hS,hws,heS,hE,hm,hU,hPG,hDen,hprod,hDiv,hQ,hQone,hRad⟩ :=
    normalized_counts_Euler_directional_normal_form w hw A hA N c hc hcount
  let E := eulerMvSeries S (integralEulerExponent (formalUnitOfSeries B hB))
  let T (x : S→ℕ) := (polynomialOrthantTail x E₀ : ℚ) + ∑ v∈U,directionalOrthantTail m v (P v) x
  obtain ⟨p,hp,hStable⟩ := grouped_orthant_mass_stable E E₀ U m hm G P
    (fun u hu => (hU u hu).1) hPG hE
  have hT := orthant_mass_solves_clipped_equation S w E Q hQ p hp T hStable
  have hT0 := grouped_orthant_mass_zero (Nat.zero_lt_one.trans hd) S w T Q hQone hT
  have hLo (x : S→ℕ) : -(1/(Fintype.card ι:ℚ)) ≤ T x := by
    have h := grouped_orthant_mass_lower_bound S w E Q E₀ U m hm G P
      (fun u hu => (hU u hu).1) hPG hE hQ hRad x
    have hh : -(1/(Fintype.card ι:ℝ)) ≤ (T x:ℝ) := by simpa only [one_div] using h
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact hh
  have hsep := directional_mass_has_at_most_one_nonunit U m (Fintype.card ι) hm hd
    E₀ P D J G hU hPG hDen hprod hT0 hLo
  obtain ⟨u,hu,huMass,hOne⟩ := single_nonunit_denominator_values U
    (fun v => MvPolynomial.eval (fun _ => (1:ℤ)) (D v)) (fun v hv => (hDen v hv).2.2)
    hd hprod hsep
  obtain ⟨r,hr⟩ := Finsupp.support_nonempty_iff.mpr (hU u hu).1
  have hur : 0<u r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
  have hUdiv (v : S→₀ℕ) (hv : v∈U) : D v ∣ weightMvPolynomial S w :=
    (Finset.dvd_prod_of_mem D hv).trans hDiv
  have hBin : D u ∣ rayBinomial (m • u) := by
    rw [rayBinomial_factor_geometric]
    exact (hDen u hu).2.1.trans (dvd_mul_right _ _)
  have hDs := primitive_direction_binomial_divisor_support u (hU u hu).1 (hU u hu).2 m hm (D u) hBin
  have hrep (n : ℕ) (hn : N≤n) : ∃ x : ι→ℕ, (∑ i,w i*x i)=n := by
    have hne : Nonempty (Rep w A n) := by
      by_contra! h
      have hh := hcount n hn
      simp [repCount] at hh
      omega
    obtain ⟨x⟩ := hne
    exact ⟨x.val,x.property.2⟩
  obtain ⟨k,hk0,hk,hb,hwk⟩ := common_base_vectors_of_mass_factor S w
    hS hw hws N hrep u r hur (hU u hu).1 (hU u hu).2 (D u) hDs (hUdiv u hu) huMass
  have hD1 (v : S→₀ℕ) (hv : v∈U) (hvne : v≠u) : D v = 1 :=
    directional_denominator_eq_one_of_distinct u v hvne.symm (hU u hu).1 (hU u hu).2
      (hU v hv).1 (hU v hv).2 m hm (weightMvPolynomial S w) (D v)
      (weight_polynomial_nonzero_constant S w k u hk hk0)
      (weight_polynomial_has_direction S w k u hk)
      (hUdiv v hv) (hDen v hv).2.1 (hOne v hv hvne)
  obtain ⟨C,hC⟩ := one_direction_clears_euler_series U u hu m E E₀ D J G hE
    (fun v hv => (hDen v hv).1) (hDen u hu).2.1 hD1
  exact ⟨B,hB,U₀,S,u,m,C,Q,k,hU0,hAB,hS,(hU u hu).1,(hU u hu).2,hm,heS,hk0,hk,hb,hwk,hQ,hC⟩

#print axioms normalized_counts_Euler_ratio_clears
end KiwiLean.P3a
