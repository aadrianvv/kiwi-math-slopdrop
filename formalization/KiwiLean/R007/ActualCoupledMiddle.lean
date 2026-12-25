import KiwiLean.R007.FiniteMiddleTube
/-! Genuine finite Gaussian persistence prices a false sign of the physical comparison in
the middle. The lattice-restricted law may be correlated with the Gaussian path. Only an
upper density on the *retained* white marginal and a shell cost on its natural rare scale
are used. In particular no independence after area conditioning is asserted. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal

theorem actual_coupled_middle {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀ {Ξ:Type} [MeasurableSpace Ξ] (ν:Measure Ξ) [IsFiniteMeasure ν]
      (g:Ξ→Ω) (U:ℝ→Ω→ℝ) (V:ℝ→Ξ→ℝ) (b:ℝ→ℝ) {T q E D R W:ℝ} {k:ℕ},
      1≤T→0<q→q<1→0<E→0≤D→0≤R→(D+E)*q^k≤1/2→
      (∀t,Measurable (U t))→(∀w,Continuous (fun t=>U t w))→
      (∀t∈Icc 0 T,J (interior T t)=ᵐ[P] U t)→Continuous b→
      (∀t∈Icc 0 T,0≤b t ∧ b t≤D*q^⌊endDepth T t⌋₊)→
      let A:={w|∀t∈Icc 0 T,U t w≤b t}
      (∀F:Set Ω,ν.real (g ⁻¹' F)≤R*P.real (A∩F))→
      ν.real (deepWitness T k (fun t z=>E*q^⌊endDepth T t⌋₊<abs (V t z-U t (g z))))≤W*P.real A →
      ν.real (deepWitness T k (fun t z=>0<V t z)) ≤
        (R*C*(D+E)*q^k/(1-q)+W)*P.real A:=by
  obtain ⟨C,c0,tube⟩:=finite_middle_tube law
  refine ⟨C,c0,?_⟩
  intro Ξ _ ν _ g U V b T q E D R W k T1 q0 q1 Ep D0 R0 small hm hc hu hb bd A dom tail
  let band:=deepWitness T k (fun t w=>b t-(D+E)*q^⌊endDepth T t⌋₊≤U t w)
  let err:=deepWitness T k (fun t z=>E*q^⌊endDepth T t⌋₊<abs (V t z-U t (g z)))
  have incl:deepWitness T k (fun t z=>0<V t z) ⊆ g ⁻¹' band ∪ err:=by
    rintro z ⟨t,xt,j,fail⟩
    by_cases large:E*q^⌊endDepth T t⌋₊<abs (V t z-U t (g z))
    · exact Or.inr ⟨t,xt,j,large⟩
    · refine Or.inl ⟨t,xt,j,?_⟩
      have L:V t z-U t (g z) ≤ E*q^⌊endDepth T t⌋₊ :=
        (le_abs_self _).trans (not_lt.mp large)
      have B:=(bd t xt).2
      linarith only [L,B,fail]
  have B:=tube T1 q0 q1 (add_pos_of_nonneg_of_pos D0 Ep) small U b hm hc hu hb (fun t xt=>(bd t xt).1)
  have H:ν.real (g ⁻¹' band)≤R*((C*(D+E)*q^k/(1-q))*P.real A):=
    (dom band).trans (mul_le_mul_of_nonneg_left B R0)
  refine (measureReal_mono incl (measure_ne_top ν _)).trans ((measureReal_union_le ..).trans ?_)
  exact (add_le_add H tail).trans_eq (by ring)
#print axioms actual_coupled_middle
end KiwiLean.R007.Gaussian
