import KiwiLean.R007.IntegerMiddleFloor
import KiwiLean.R007.ExactCenterToAll
import KiwiLean.R007.ExactTemperaturePrices

/-! The integer-only middle survival theorem on the actual Gaussian
space transfers to the complete genuine geometric pair. Both endpoints
are glued by the finite central-to-all theorem. Fixed early threshold
and fixed-fraction late threshold therefore cost only a fixed positive
factor, not an extra persistence exponent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.Switch.Low KiwiLean.R007.Switch.Low.Sharp KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low.Middle
open scoped ENNReal Topology

abbrev CentralIndex (K H:ℕ) := {k:ℕ // K≤k ∧ k≤H}

def physicalMiddleRead {Ω X:Type}{d K H:ℕ} (M:ℝ)
    (F:Ω×X→ArrayPair d)(k:CentralIndex K H)(z:Ω×X):ℝ :=
  -raw (F z) k.val/(2*M*sqrt (k.val:ℝ))

theorem physical_middle_is_central {Ω X:Type} {d K H:ℕ} (M:ℝ)(mp:0<M)(kp:0<K)
    (F:Ω×X→ArrayPair d):
    {z | ∀ k:CentralIndex K H,physicalMiddleRead M F k z≤0} =
      F ⁻¹' centralCuts d K H :=by
  ext z
  change (∀k:CentralIndex K H, -raw (F z) k.val/(2*M*sqrt (k.val:ℝ))≤0) ↔ _
  constructor
  · intro h k hk kh
    have p:0<(k:ℝ):=by exact_mod_cast kp.trans_le hk
    have L:0<2*M*sqrt (k:ℝ):=by positivity
    have R:0≤raw (F z) k:=by
      have I: -raw (F z) k≤0:=by
        have h1:= (div_le_iff₀ L).mp (h ⟨k,hk,kh⟩)
        simpa only [zero_mul] using h1
      linarith
    unfold raw at R
    exact_mod_cast sub_nonneg.mp R
  · intro h k
    have p:0<(k.val:ℝ):=by exact_mod_cast kp.trans_le k.property.1
    have R:0≤raw (F z) k.val:=by
      unfold raw;apply sub_nonneg.mpr;exact_mod_cast h k.val k.property.1 k.property.2
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr R) (by positivity)

/-- The domain of the middle is fixed to real log-time integer cuts.
The scalar C is the native universal near-contact constant. The only
probabilistic hypothesis linking the Gaussian realization to the
true geometric sampler is the retained physical error price. -/
theorem physical_integer_to_full_floor
    {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀{X:Type}[MeasurableSpace X](V:Measure X)[IsProbabilityMeasure V]
      {M:ℝ}(mp:0<M){d P₀ Q₀:ℕ}(_pp:0<P₀)(_ord:P₀≤Q₀)
      (_fit:ceiling 1≤sqrt (P₀:ℝ))(_last:Q₀+Q₀≤d)(_temp:2*(Q₀:ℝ)≤M)
      {B:ℝ}(_bp:0<B)(_cover:sqrt (d:ℝ)≤B*sqrt ((Q₀+Q₀:ℕ):ℝ))
      (_big:2*sqrt ((P₀+P₀:ℕ):ℝ)≤M)(_big':4≤M*sqrt ((Q₀+Q₀:ℕ):ℝ))
      (F:Ω×X→ArrayPair d)(_lawF:MeasurePreserving F (P.prod V) (pairLaw (boltzTilt M mp) d))
      (U:ℝ→Ω→ℝ)(b τ:ℝ→ℝ){q E D W:ℝ}{j:ℕ}
      (_T1:1≤log ((d:ℝ)+1))(_q0:0<q)(_q1:q<1)(_Ep:0<E)(_D0:0≤D)
      (_small:(D+E)*q^j≤1/2)(_cost:C*(D+E)*q^j/(1-q)+W≤1/2)
      (_meas:∀t,Measurable (U t))(_cont:∀w,Continuous (fun t=>U t w))
      (_rep:∀t∈Icc 0 (log ((d:ℝ)+1)),J (interior (log ((d:ℝ)+1)) t)=ᵐ[P] U t)
      (_mb:Continuous b)
      (_bound:∀t∈Icc 0 (log ((d:ℝ)+1)),0≤b t ∧
        b t≤D*q^⌊endDepth (log ((d:ℝ)+1)) t⌋₊)
      (_deep:∀k:CentralIndex (P₀+P₀) (Q₀+Q₀),
        j≤⌊endDepth (log ((d:ℝ)+1)) (log (k.val:ℝ))⌋₊)
      (_tol:∀k:CentralIndex (P₀+P₀) (Q₀+Q₀),
        τ (log (k.val:ℝ))≤E*q^⌊endDepth (log ((d:ℝ)+1)) (log (k.val:ℝ))⌋₊),
      let A:={w|∀t∈Icc 0 (log ((d:ℝ)+1)),U t w≤b t}
      MeasurableSet A→
      ((P.restrict A).prod V).real {z|∃k:CentralIndex (P₀+P₀) (Q₀+Q₀),
        τ (log (k.val:ℝ))<abs (physicalMiddleRead M F k z-U (log (k.val:ℝ)) z.1)}≤W*P.real A →
      P.real A*(markFee^2/(102400*B*((P₀+P₀:ℕ):ℝ)))≤
        (pairLaw (boltzTilt M mp) d).real (bare d (M*sqrt ((Q₀+Q₀:ℕ):ℝ)/2)) :=by
  obtain ⟨C,c0,S⟩:=finite_integer_middle_floor law
  refine ⟨C,c0,?_⟩
  intro X _ V _ M mp d P₀ Q₀ pp ord fit last temp B bp cover big big' F lawF U b τ q E D W j T1 q0 q1 Ep D0 small cost meas cont rep mb bound deep tol A ma tail
  let K:=P₀+P₀
  let H:=Q₀+Q₀
  have Kp:0<K:=by omega
  have tv (k:CentralIndex K H):log (k.val:ℝ)∈Icc 0 (log ((d:ℝ)+1)):=by
    have kp:0<k.val:=Kp.trans_le k.property.1
    have kr:0<(k.val:ℝ):=by exact_mod_cast kp
    have kl:1≤(k.val:ℝ):=by exact_mod_cast kp
    have hi:(k.val:ℝ)≤(d:ℝ):=by exact_mod_cast k.property.2.trans last
    exact ⟨log_nonneg kl,log_le_log kr (hi.trans (by linarith))⟩
  have S' := S V U (physicalMiddleRead (K:=K) (H:=H) M F) b τ
    (fun k=>log (k.val:ℝ)) T1 q0 q1 Ep D0 small meas cont rep mb bound tv deep tol ma tail
  rw [physical_middle_is_central M mp Kp F,
      lawF.measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet] at S'
  have low:P.real A/2≤(pairLaw (boltzTilt M mp) d).real (centralCuts d K H):=by
    apply le_trans _ S'
    have nz:0≤P.real A:=measureReal_nonneg
    nlinarith only [mul_le_mul_of_nonneg_right cost nz]
  have e:=central_to_all_lower mp pp ord fit last temp bp cover big big'
  have K0:0<(K:ℝ):=by exact_mod_cast Kp
  have fee0:0≤markFee^2/(51200*B*(K:ℝ)):=by positivity
  apply le_trans _ e
  have L:=mul_le_mul_of_nonneg_right low fee0
  calc
    _ = P.real A/2*(markFee^2/(51200*B*(K:ℝ))) :=by field_simp [bp.ne',K0.ne'];ring
    _ ≤ _ := L

theorem bare_price_le_signPrice {M:ℝ}(mp:0<M)(d:ℕ)(y:ℝ):
    (pairLaw (boltzTilt M mp) d).real (bare d y) ≤ BlockFourier.Temperature.signPrice mp d:=by
  unfold BlockFourier.Temperature.signPrice
  apply measureReal_mono _ (measure_ne_top _ _)
  intro v hv
  apply (BlockFourier.Temperature.accepted_iff v).mpr
  exact hv.1

theorem scaled_floor_from_bare {M:ℝ}(mp:0<M)(d:ℕ)(y L K:ℝ)(Kp:0<K)
    (Q:ℝ)(b:ℝ)(hp:0≤L)(h:Q*K≤(pairLaw (boltzTilt M mp) d).real (bare d y))
    (floor:b≤L*Q):
    b*K≤L*BlockFourier.Temperature.signPrice mp d:=by
  calc b*K≤(L*Q)*K:=mul_le_mul_of_nonneg_right floor Kp.le
       _=L*(Q*K):=by ring
       _≤L*BlockFourier.Temperature.signPrice mp d:=mul_le_mul_of_nonneg_left
          (h.trans (bare_price_le_signPrice mp d y)) hp

#print axioms physical_integer_to_full_floor
#print axioms scaled_floor_from_bare
end KiwiLean.R007.Gaussian
