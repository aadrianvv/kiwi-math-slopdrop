import KiwiLean.R404.Dec24GPSOffsetAnnulusRead
import KiwiLean.R404.Dec23GPSInteriorPairWeak
import KiwiLean.R404.Dec24GPSNativeEventIdentities

/-! No direct arc-straightening axiom or second compact crossing convention.
Every discrete bit is the genuine event on the sampled hexagonal lattice;
its limit is read from the one GPS native state. The outermost bit is
complemented, so marginal convergence would not be sufficient. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Function Metric MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
theorem native_located_bit {R:ℕ→ℝ}(grow:Tendsto R atTop atTop){p:ℝ→Icc (0:ℝ) 1}
    (chart:GPSArc.InteriorArcCharts PhysicalPlane)
    {q C β:ℝ}(qp:0<q)(q1:q≤1)(C0:0≤C)(bp:0<β)(physical:ShortcutUnitPublishedInputs p q C β)
    (ν:Measure State)[IsFiniteMeasure ν](z:PhysicalPlane){r b:ℝ}(rp:0<r)(rb:r<b)
    (good:ShortcutDiagonalGood (fun t=>ν.real (interiorQuadTopology.limitAnnulus z t.1 t.2)) r b):
    WeaklyCalibratedBit (fun n=>siteLaw (p (R n))) ν (fun n=>interiorEncode (R n))
      (fun n=>locatedDiskArm (R n) z r b) (interiorQuadTopology.limitAnnulus z r b) := by
  have E (n:ℕ) : locatedDiskArm (R n) z r b =
      {ω|shortcutConnection (R n) (closedBall z r) (shortcutClosedExterior z b) ω} := by
    ext ω; exact mem_locatedDiskArm_iff_shortcutConnection
  simp only [E]
  exact calibrated_offset_annulus interiorEncode interiorEncode_realizes grow chart qp q1 C0 bp physical ν z z rp
    (by simpa only [dist_self,add_zero] using rb) good

theorem native_macro_boolean {ι:Type*} [Fintype ι] (ν:ProbabilityMeasure State)
    {R:ℕ→ℝ} (hR₀:∀n,0<R n) (hR:Tendsto R atTop atTop) {p:ℝ→Icc (0:ℝ) 1}
    (hWeak:Tendsto (fun n=>meshStateLaw (⟨R n,hR₀ n⟩,p (R n))) atTop (𝓝 ν))
    (straighten:GPSArc.InteriorArcCharts PhysicalPlane)
    {q C β:ℝ}(hq:0<q)(hq₁:q≤1)(hC:0≤C)(hβ:0<β)(raw:ShortcutUnitPublishedInputs p q C β)
    (z : ι → PhysicalPlane) (o : ι) (hz0 : z o = 0)
    {a b δ Kcut : ℝ} (ha : 0 < a) (haδ : a ≤ δ) (hab : a < b) (hδK : δ < Kcut)
    (hSep : ∀ i : {i // i ≠ o}, 2*δ < dist (z o) (z i.val))
    (hArmGood : ∀ i, ShortcutDiagonalGood (fun t => (ν : Measure State).real
      (interiorQuadTopology.limitAnnulus (z i) t.1 t.2)) a b)
    (hPairGood : ∀ i : {i // i ≠ o}, ShortcutRightGood
      (fun r => (ν : Measure State).real (interiorQuadTopology.limitPair (z o) (z i.val) r)) δ)
    (hExitGood : ShortcutDiagonalGood (fun t => (ν : Measure State).real
      (interiorQuadTopology.limitAnnulus 0 t.1 t.2)) δ Kcut) :
    Tendsto (fun n => (siteLaw (p (R n))).real (jointLocatedDiskArms (R n) a b z))
      atTop (𝓝 ((ν : Measure State).real (⋂ i, interiorQuadTopology.limitAnnulus (z i) a b))) ∧
    Tendsto (fun n => (siteLaw (p (R n))).real
      (jointLocatedDiskArms (R n) a b z ∩ euclideanProxyEvent (R n) δ Kcut z o)) atTop
      (𝓝 ((ν : Measure State).real ((⋂ i, interiorQuadTopology.limitAnnulus (z i) a b) ∩
        ((⋂ i : {i // i ≠ o}, interiorQuadTopology.limitPair (z o) (z i.val) δ) ∩ (interiorQuadTopology.limitAnnulus 0 δ Kcut)ᶜ)))) := by
  classical
  let μ (n : ℕ) := siteLaw (p (R n))
  let F (n : ℕ) := interiorEncode (R n)
  have hLaw (n : ℕ) : MeasurePreserving (F n) (μ n)
      (meshStateLaw (⟨R n,hR₀ n⟩,p (R n)) : Measure State) :=
    by
      refine ⟨interiorEncode_measurable _ (hR₀ n),?_⟩
      change (siteLaw (p (R n))).map (interiorEncode (R n)) =
        (siteLaw (p (R n))).map (encode (R n) (hR₀ n))
      congr 1
      funext w
      simp only [interiorEncode,dite_eq_left (hR₀ n)]
  let A (i : ι) (n : ℕ) := locatedDiskArm (R n) (z i) a b
  let LA (i : ι) := interiorQuadTopology.limitAnnulus (z i) a b
  let P (i : {i // i ≠ o}) (n : ℕ) := fullPlaneDiskPairTest (R n) δ (z o) (z i.val)
  let LP (i : {i // i ≠ o}) := interiorQuadTopology.limitPair (z o) (z i.val) δ
  let Cexit (n : ℕ) := locatedDiskArm (R n) 0 δ Kcut
  let LCexit := interiorQuadTopology.limitAnnulus 0 δ Kcut
  have hA (i : ι) : WeaklyCalibratedBit μ (ν : Measure State) F (A i) (LA i) :=
    native_located_bit hR straighten hq hq₁ hC hβ raw (ν : Measure State)
      (z i) ha hab (hArmGood i)
  have hδ : 0 < δ := ha.trans_le haδ
  have hP (i : {i // i ≠ o}) : WeaklyCalibratedBit μ (ν : Measure State) F (P i) (LP i) :=
    interior_pair_weakly_calibrated hR straighten hq hq₁ hC hβ raw (ν : Measure State)
      (z o) (z i.val) hδ (hSep i) (hPairGood i)
  have hExit : WeaklyCalibratedBit μ (ν : Measure State) F Cexit LCexit :=
    native_located_bit hR straighten hq hq₁ hC hβ raw (ν : Measure State)
      0 hδ hδK hExitGood
  have jmA (n : ℕ) : MeasurableSet (⋂ i, A i n) :=
    MeasurableSet.iInter (fun i => (hA i).discrete_measurable n)
  have jmLA : MeasurableSet (⋂ i, LA i) :=
    MeasurableSet.iInter (fun i => (hA i).limit_measurable)
  refine ⟨?_, ?_⟩
  · change Tendsto (fun n => (μ n).real (⋂ i, A i n)) atTop (𝓝 ((ν : Measure State).real (⋂ i, LA i)))
    apply tendsto_measureReal_of_weaklyCalibratedBits μ hWeak F hLaw A LA hA
      _ _ jmA jmLA
    intro n x y H
    simp only [mem_iInter, H]
  · let I := ι ⊕ ({i // i ≠ o} ⊕ Unit)
    let tests : I → ℕ → Set Config
      | .inl i => A i
      | .inr (.inl i) => P i
      | .inr (.inr _) => Cexit
    let limits : I → Set State
      | .inl i => LA i
      | .inr (.inl i) => LP i
      | .inr (.inr _) => LCexit
    have hc (i : I) : WeaklyCalibratedBit μ (ν : Measure State) F (tests i) (limits i) := by
      rcases i with i | i
      · exact hA i
      rcases i with i | i
      · exact hP i
      · exact hExit
    let J (n : ℕ) := (⋂ i, A i n) ∩ ((⋂ i, P i n) ∩ (Cexit n)ᶜ)
    let LJ := (⋂ i, LA i) ∩ ((⋂ i, LP i) ∩ LCexitᶜ)
    have hJ (n : ℕ) : MeasurableSet (J n) := (jmA n).inter
      ((MeasurableSet.iInter (fun i => (hP i).discrete_measurable n)).inter
        (hExit.discrete_measurable n).compl)
    have hLJ : MeasurableSet LJ := jmLA.inter
      ((MeasurableSet.iInter (fun i => (hP i).limit_measurable)).inter hExit.limit_measurable.compl)
    have H := tendsto_measureReal_of_weaklyCalibratedBits μ hWeak F hLaw tests limits hc J LJ hJ hLJ
      (fun n x y h => by
        have h₁ (i : ι) : x ∈ A i n ↔ y ∈ LA i := h (.inl i)
        have h₂ (i : {i // i ≠ o}) : x ∈ P i n ↔ y ∈ LP i := h (.inr (.inl i))
        have h₃ : x ∈ Cexit n ↔ y ∈ LCexit := h (.inr (.inr ()))
        simp only [J, LJ, mem_inter_iff, mem_iInter, mem_compl_iff, h₁, h₂, h₃])
    refine H.congr (fun n => ?_)
    rw [joint_arms_proxy_eq_unrestricted_boolean _ _ _ _ _ z o hz0 haδ]


#print axioms native_located_bit
#print axioms native_macro_boolean
end KiwiLean.R404.Triangular.GPSPlane
end
