import KiwiLean.R007.OrdinaryMiddleFloor
/-! For the lower bound on the ORIGINAL partition probability it is enough
to pay the approximation at the **integer thresholds only**. Continuous
interpolation is needed in the opposite direction, not for this theorem.
No cardinality factor is paid for the integer queries. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal

theorem finite_integer_middle_floor {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀{X K:Type}[MeasurableSpace X](V:Measure X)[IsProbabilityMeasure V]
      (U:ℝ→Ω→ℝ)(Y:K→Ω×X→ℝ)(b τ:ℝ→ℝ)(t:K→ℝ){T q E D W:ℝ}{j:ℕ},
      1≤T→0<q→q<1→0<E→0≤D→(D+E)*q^j≤1/2→
      (∀t,Measurable (U t))→(∀w,Continuous (fun t=>U t w))→
      (∀t∈Icc 0 T,J (interior T t)=ᵐ[P] U t)→Continuous b→
      (∀t∈Icc 0 T,0≤b t ∧ b t≤D*q^⌊endDepth T t⌋₊)→
      (∀k,t k∈Icc 0 T)→(∀k,j≤⌊endDepth T (t k)⌋₊)→
      (∀k,τ (t k)≤E*q^⌊endDepth T (t k)⌋₊)→
      let A:={w|∀t∈Icc 0 T,U t w≤b t}
      MeasurableSet A→
      let Q:=(P.restrict A).prod V
      Q.real {z|∃k,τ (t k)<abs (Y k z-U (t k) z.1)}≤W*P.real A →
      (1-(C*(D+E)*q^j/(1-q)+W))*P.real A≤
        (P.prod V).real {z|∀k,Y k z≤0}:=by
  obtain ⟨C,c0,S⟩:=finite_middle_tube law
  refine ⟨C,c0,?_⟩
  intro X K _ V _ U Y b τ t T q E D W j T1 q0 q1 Ep D0 small meas cont rep mb bound tv deep tol A ma Q tail
  let band:=deepWitness T j (fun s w=>b s-(D+E)*q^⌊endDepth T s⌋₊≤U s w)
  let bad:Set (Ω×X):={z|∃k,0<Y k z}
  let err:Set (Ω×X):={z|∃k,τ (t k)<abs (Y k z-U (t k) z.1)}
  have sub:bad⊆Prod.fst ⁻¹' band ∪err:=by
    rintro z ⟨k,fail⟩
    by_cases large:τ (t k)<abs (Y k z-U (t k) z.1)
    · exact Or.inr ⟨k,large⟩
    · refine Or.inl ⟨t k,tv k,deep k,?_⟩
      have L: Y k z-U (t k) z.1≤E*q^⌊endDepth T (t k)⌋₊:=
        (le_abs_self _).trans ((not_lt.mp large).trans (tol k))
      have B:=(bound (t k) (tv k)).2
      linarith only [L,B,fail]
  have F:=S T1 q0 q1 (add_pos_of_nonneg_of_pos D0 Ep) small U b meas cont rep mb (fun v hv=>(bound v hv).1)
  have Z:Q.real univ=P.real A:=by
    simpa only [preimage_univ,inter_univ] using retained_fst_event P V A ma univ
  have Bp:Q.real bad≤(C*(D+E)*q^j/(1-q)+W)*P.real A:=by
    refine (measureReal_mono sub (measure_ne_top Q _)).trans ((measureReal_union_le ..).trans ?_)
    rw [show Q.real (Prod.fst ⁻¹' band)=P.real (A∩band) by exact retained_fst_event P V A ma band]
    exact (add_le_add F tail).trans_eq (by ring)
  have Bc:badᶜ={z|∀k,Y k z≤0}:=by ext z;simp [bad,not_lt]
  have cap:Q.real univ≤Q.real bad+Q.real badᶜ:=by
    simpa only [union_compl_self] using measureReal_union_le (μ:=Q) bad badᶜ
  have dom:Q.real badᶜ≤(P.prod V).real badᶜ:=by
    change (((P.restrict A).prod V) badᶜ).toReal≤_
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ENNReal.toReal_mono (measure_ne_top (P.prod V) _) (Measure.restrict_le_self _)
  rw [←Bc]
  rw [Z] at cap
  linarith only [cap,Bp,dom]
#print axioms finite_integer_middle_floor
end KiwiLean.R007.Gaussian
