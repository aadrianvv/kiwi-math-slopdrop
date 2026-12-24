import KiwiLean.R404.Dec24ShapeHeavyStripGeometry
/-! FISHER's three ordinary RSW events plus the already proved one-arm
second moment give a positive probability to a *massive* connection to
the lower crossing. Every success is read in its own fresh strip. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
theorem tripleProb {S:Set Site} (hs:S.Finite) (p:Set.Icc (0:ℝ) 1) (peak z:Site) (t:ℕ)
    {a b c:ℝ} (bp:0≤b) (cp:0≤c)
    (pa:a≤(colorsOnLaw S p).real (smallCircuitTrial S z t))
    (pb:b≤(colorsOnLaw S p).real (largeCircuitTrial S peak t))
    (pc:c≤(colorsOnLaw S p).real (bridgeWalkTrial S peak z t)) :
    a*b*c ≤ (siteLaw p).real (readColors S ⁻¹' tripleTest S peak z t) := by
  let _ : Fintype S:=hs.fintype
  let μ:=colorsOnLaw S p
  have H:a*b*c≤μ.real (smallCircuitTrial S z t)*μ.real (largeCircuitTrial S peak t)*μ.real (bridgeWalkTrial S peak z t) :=
    mul_le_mul (mul_le_mul pa pb bp measureReal_nonneg) pc cp (mul_nonneg measureReal_nonneg measureReal_nonneg)
  have J:=finiteColorLaw_harris_three p (smallCircuitTrial_increasing S z t)
      (largeCircuitTrial_increasing S peak t) (bridgeWalkTrial_increasing S peak z t)
  rw [← map_measureReal_apply (measurePreserving_readColors S p).measurable (Set.to_countable _).measurableSet,
    (measurePreserving_readColors S p).map_eq]
  exact H.trans J
theorem tripleReads {S:Set Site} (hs:S.Finite) (peak z:Site) (t:ℕ) :
    EventReads hs.toFinset (readColors S ⁻¹' tripleTest S peak z t) := by
  intro ω ν he
  have e: readColors S ω=readColors S ν:=funext fun x=>he (by simp)
  exact congrArg (fun b=>b∈tripleTest S peak z t) e
theorem heavy_strip_price {n t:ℕ} (hn:0<n) (ht:20≤t) (u:Fin (n+1)→Site)
    (hu:∀i:Fin n,adjacent (u i.castSucc) (u i.succ)) (col:ℤ) (top:ℝ) (peak z:Site)
    (hp:peak∈Set.range u) (colp:|peak.1-col|≤2*(t:ℤ)) (near:latticeDist peak z≤5*t)
    (out:∃a∈Set.range u,a∉boxAround peak (11*t))
    (fresh:boxAround z t⊆aboveCrossing u t col top)
    (p:Set.Icc (0:ℝ) 1) {a b c K k:ℝ} (bp:0≤b) (cp:0≤c) (Kp:0≤K) (kp:0<k)
    (pa:a≤(colorsOnLaw (stripTrialDomain t col peak) p).real (smallCircuitTrial (stripTrialDomain t col peak) z t))
    (pb:b≤(colorsOnLaw (stripTrialDomain t col peak) p).real (largeCircuitTrial (stripTrialDomain t col peak) peak t))
    (pc:c≤(colorsOnLaw (stripTrialDomain t col peak) p).real (bridgeWalkTrial (stripTrialDomain t col peak) peak z t))
    (upper:∀(x:Site)(L:ℕ),0<L→L≤3*t→(siteLaw p).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent))
    (lower:∀x∈reservoirCore z t,k*((3*t:ℕ):ℝ)^(-armExponent)≤(siteLaw p).real (fullPlaneArm x (3*t))) :
    a*b*c*((coreFirstConstant k)^2/(4*coreSecondConstant K)) ≤
      (colorsOnLaw (aboveCrossing u t col top) p).real (heavyTrial (aboveCrossing u t col top)
        (stripTrialDomain t col peak) (Set.range u) (reservoirCore z t) (reservoirCoreThreshold k t)) := by
  let S:=stripTrialDomain t col peak
  let F:=aboveCrossing u t col top
  let A:=readColors S ⁻¹' tripleTest S peak z t
  let B:=SupportedColorTest.armCountTest (reservoirCore z t) (3*t) (reservoirCoreThreshold k t)
  let μ:=siteLaw p
  have sf:=finite_stripTrialDomain t col peak
  have priceA:=tripleProb sf p peak z t bp cp pa pb pc
  have priceB:=reservoirCore_test_probability p z (show 0<t by omega) Kp kp upper lower
  have h0:0≤(coreFirstConstant k)^2/(4*coreSecondConstant K):=by
    exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (coreSecondConstant_pos K).le)
  have full : a*b*c*((coreFirstConstant k)^2/(4*coreSecondConstant K))≤μ.real (A∩ B.event) := by
    refine (mul_le_mul priceA priceB h0 measureReal_nonneg).trans ?_
    exact siteLaw_harris_increasing p (tripleReads sf peak z t) B.reads
      (fun _ _ h h' => triple_increasing S peak z t h (fun x hx=>h' x.val hx))
      (SupportedColorTest.armCountTest_increasing _ _ _)
  let E:=heavyTrial F S (Set.range u) (reservoirCore z t) (reservoirCoreThreshold k t)
  have me:MeasurableSet E:=heavy_measurable F S _ sf _ _
  have sub:A∩B.event⊆readColors F ⁻¹' E:=fun _ h=>heavy_of_triple_arm hn ht u hu col top peak z hp colp near out fresh _ h.1 h.2
  have mp:=measurePreserving_readColors F p
  have eq:(siteLaw p).real (readColors F ⁻¹' E)=(colorsOnLaw F p).real E:=by
    rw [← map_measureReal_apply mp.measurable me,mp.map_eq]
  exact (full.trans (measureReal_mono sub)).trans_eq eq
#print axioms heavy_strip_price
end KiwiLean.R404.Triangular.Shape
