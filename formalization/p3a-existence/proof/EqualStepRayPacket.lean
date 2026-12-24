import GroupedRayIsolation

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

/-- Each primitive direction can be represented by rays with one common
step. The original numerator vanishes fiberwise in the direction quotient. -/
theorem equal_step_directional_ray_packet {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : Finset ℕ) (w : ι→ℕ)
    (E : MvPowerSeries S ℤ) (P : MvPolynomial S ℤ)
    (hE : (weightMvPolynomial S w:MvPowerSeries S ℤ)*E=P)
    (U : Finset (S→₀ℕ)) (m : ℕ) (hm : 0<m)
    (hU : ∀ u∈U,u≠0 ∧ Finset.univ.gcd (fun i => u i)=1)
    (E₀ : MvPolynomial S ℤ) (G : (S→₀ℕ)→MvPowerSeries S ℤ)
    (N : (S→₀ℕ)→MvPolynomial S ℤ)
    (hs : E=(E₀:MvPowerSeries S ℤ)+∑ u∈U,G u)
    (hG : ∀ u∈U,(rayBinomial (m • u):MvPowerSeries S ℤ)*G u=N u) :
    ∀ u∈U,∀ r : S, 0<u r →
      directionProjectionRing u r (N u)=0 ∧
      G u = ∑ a∈(N u).support,weightedEulerRay a (m • u) ((N u).coeff a) := by
  classical
  intro u hu r hr
  let W := weightMvPolynomial S w
  let D := fun v : S→₀ℕ => rayBinomial (m • v)
  have he : W*(E₀*(∏ k∈U,D k)+(∑ j∈U,N j*(∏ k∈U.erase j,D k)))=P*(∏ k∈U,D k) := by
    apply clear_grouped_series_denominators U W P E₀ N D G hG
    simpa only [←hs,W] using hE
  have he' : W*(∑ j∈U,N j*(∏ k∈U.erase j,D k))=
      (P-W*E₀)*(∏ k∈U,D k) := by
    linear_combination he
  have hz : directionProjectionRing u r (D u)=0 := by
    dsimp only [D]
    rw [rayBinomial,directionProjectionRing_kills_binomial_iff]
    funext j
    simp only [directionProjection_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_mul,Nat.cast_id,
      Pi.zero_apply]
    ring
  have hother (j : S→₀ℕ) (hj : j∈U) (hne : j≠u) :
      directionProjectionRing u r (D j)≠0 :=
    direction_projection_other_binomial u j r hr m hm (hU u hu).1 (hU u hu).2 (hU j hj).2 hne.symm
  refine ⟨directional_numerator_vanishes U u hu (directionProjectionRing u r)
    W (P-W*E₀) N D (directionProjection_weight_nonzero S w u r) hz hother he',?_⟩
  have hne : m • u≠0 := by
    intro hz
    have H := DFunLike.congr_fun hz r
    exact (Nat.mul_ne_zero hm.ne' hr.ne') (by simpa [Finsupp.smul_apply] using H)
  have H := congrArg (fun F : MvPowerSeries S ℤ => eulerRay (m • u)*F) (hG u hu)
  rw [←mul_assoc,mul_comm (eulerRay _) _, rayBinomial,eulerRay_inverse _ hne,one_mul] at H
  rw [H]
  conv_lhs => rw [MvPolynomial.as_sum (N u)]
  change eulerRay (m • u)*
    (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial S ℤ →+* MvPowerSeries S ℤ) _=_
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hmo : (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial S ℤ →+* MvPowerSeries S ℤ)
      (MvPolynomial.monomial a ((N u).coeff a))=monomial a ((N u).coeff a) :=
    MvPolynomial.coe_monomial _ _
  rw [hmo,weightedEulerRay,ite_eq_right hne,mul_comm]

#print axioms equal_step_directional_ray_packet
end KiwiLean.P3a
