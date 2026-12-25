import KiwiLean.R007.IntegerMiddleFloor
/-! The same retained rare-event integer-middle price is uniform for every marked cap, without changing its probability law or assuming that the cap is independent or measurable. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal

theorem retained_integer_middle_marked {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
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
      ∀B:Set (Ω×X),|Q.real B-Q.real (B∩{z|∀k,Y k z≤0})|≤
        (C*(D+E)*q^j/(1-q)+W)*P.real A:=by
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
  have Bp:Q.real bad≤(C*(D+E)*q^j/(1-q)+W)*P.real A:=by
    refine (measureReal_mono sub (measure_ne_top Q _)).trans ((measureReal_union_le ..).trans ?_)
    rw [show Q.real (Prod.fst ⁻¹' band)=P.real (A∩band) by exact retained_fst_event P V A ma band]
    exact (add_le_add F tail).trans_eq (by ring)
  intro B
  let G:={z:Ω×X|∀k,Y k z≤0}
  have Bc:badᶜ=G:=by ext z;simp [bad,G,not_lt]
  have mono:Q.real (B∩G)≤Q.real B:=measureReal_mono (inter_subset_left ..) (measure_ne_top Q _)
  have incl:B⊆(B∩G)∪bad:=by
    intro z hz
    by_cases q:z∈bad
    · exact Or.inr q
    · left;refine ⟨hz,?_⟩
      rw [←Bc];exact q
  have cap:Q.real B≤Q.real (B∩G)+Q.real bad:=
    (measureReal_mono incl (measure_ne_top Q _)).trans (measureReal_union_le ..)
  change |Q.real B-Q.real (B∩G)|≤_
  rw [abs_of_nonneg (sub_nonneg.mpr mono)]
  linarith only [cap,Bp]
#print axioms retained_integer_middle_marked
end KiwiLean.R007.Gaussian
