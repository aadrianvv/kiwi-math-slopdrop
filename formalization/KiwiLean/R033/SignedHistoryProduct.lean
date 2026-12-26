import KiwiLean.R033.DyadicSymmetricConvergence

/-! Conditional independence of the *entire* two reverse histories.
The conditioning event is a rectangle even for continuous-time tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal MeasureTheory Topology

theorem signs_after_conditioning {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {W : Measure Ω} [IsProbabilityMeasure W] {U : Measure X} [IsProbabilityMeasure U]
    {u v : Ω → X} (law : MeasurePreserving (fun z => (u z,v z)) W (U.prod U))
    {A : Set X} (ma : MeasurableSet A) {E : Set Ω}
    (ev : E = (fun z => (u z,v z)) ⁻¹' (A ×ˢ A))
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (p : MeasurePreserving u (ProbabilityTheory.cond W E) P)
    (q : MeasurePreserving v (ProbabilityTheory.cond W E) Q) :
    MeasurePreserving (fun z => (u z,v z)) (ProbabilityTheory.cond W E) (P.prod Q) := by
  let R := ProbabilityTheory.cond W E
  let μ := ProbabilityTheory.cond U A
  have pm : IsProbabilityMeasure R := by
    constructor
    have e := p.measure_preimage MeasurableSet.univ.nullMeasurableSet
    simpa [R] using e
  have pos : W E ≠ 0 := by
    intro hz
    have H := pm.measure_univ
    simp [R,ProbabilityTheory.cond,hz] at H
  have mass : W E = U A * U A := by
    rw [ev,law.measure_preimage (ma.prod ma).nullMeasurableSet,Measure.prod_prod]
  have nz : U A ≠ 0 := by intro h; simp [h] at mass; exact pos mass
  let _ : IsProbabilityMeasure μ := cond_isProbabilityMeasure nz
  have pair : MeasurePreserving (fun z => (u z,v z)) R (μ.prod μ) := by
    refine ⟨law.measurable, (Measure.prod_eq ?_).symm⟩
    intro S T ms mt
    have test := law.measurable (ms.prod mt)
    have meet : E ∩ (fun z => (u z,v z)) ⁻¹' (S ×ˢ T) =
        (fun z => (u z,v z)) ⁻¹' ((A ∩ S) ×ˢ (A ∩ T)) := by
      rw [ev]
      ext z
      simp only [mem_preimage,mem_prod,mem_inter_iff]
      tauto
    unfold R μ
    rw [Measure.map_apply law.measurable (ms.prod mt), cond_apply' test,
      cond_apply' ms,cond_apply' mt,mass,meet,
      law.measure_preimage ((ma.inter ms).prod (ma.inter mt)).nullMeasurableSet,
      Measure.prod_prod, ENNReal.mul_inv (by simp [nz]) (by simp [nz])]
    ac_rfl
  have p' : MeasurePreserving u R μ := measurePreserving_fst.comp pair
  have q' : MeasurePreserving v R μ := measurePreserving_snd.comp pair
  rw [show P = μ from p.map_eq.symm.trans p'.map_eq, show Q = μ from q.map_eq.symm.trans q'.map_eq]
  exact pair

theorem dyadic_joint_convergence (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h K : ℕ → ℕ} (big : Tendsto K atTop atTop)
    (h2 : ∀ n, 2 ≤ h n) (dy : ∀ n, (h n:ℝ)+2 = actualStart (K n))
    {s L η : ℝ} (lp : 0 ≤ L) (ep : 0 ≤ η) :
    ∃ (P : ℕ → ProbabilityMeasure (ReverseHistory × ReverseHistory))
      (μ : ProbabilityMeasure ReverseHistory),
      (∀ n, MeasurePreserving (fun z => (reversePhysicalHistory F (h n) (K n) false s z,
        reversePhysicalHistory F (h n) (K n) true s z))
        (ProbabilityTheory.cond W (dyadicWallEvent F (h n) (K n) s
          (symmetricReverseWall s L η (K n)))) (P n : Measure _)) ∧
      Tendsto P atTop (𝓝 (μ.prod μ)) ∧
      ReverseInvariant μ (reverseProposals F s) s (reverseEndWall s L η) := by
  obtain ⟨P,μ,i,_,lim⟩ := dyadic_symmetric_convergence F W ind noise big h2 dy
    (s:=s) lp ep
  refine ⟨fun n => (P false n).prod (P true n),μ,?_,
    (ProbabilityMeasure.continuous_prod.tendsto _).comp
      ((lim false).2.1.prodMk_nhds (lim true).2.1),i⟩
  intro n
  obtain ⟨U,_,joint⟩ := signed_joint_history F W ind noise (h n) (K n) s
  let f := symmetricReverseWall s L η (K n)
  let b := cutClock (K n)-s
  have E := signed_history_event F (dy n) false s (log 2-b) f
  dsimp only at E
  rw [show log 2-b+(cutClock (K n)-s) = log 2 from sub_add_cancel _ _] at E
  exact signs_after_conditioning (joint false) (historyTest_meas ..) E
    ((lim false).1 n) ((lim true).1 n)

#print axioms dyadic_joint_convergence
end KiwiLean.R033
