import KiwiLean.R404.Dec24GPSOriginalFiniteStencil
import KiwiLean.R404.Dec23SchoenfliesRelativeAdapter

/-! Optional native Jordan-Schoenflies specialization. The interior chart
assumption is discharged by the pinned Apache-2.0 donor theorem; all
probabilistic hypotheses remain explicit. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross.SignedAreaStencil
open Set Filter Real Metric MeasureTheory ProbabilityTheory GPSPlane KiwiLean.R398.Arm Pivotal KiwiLean.R404.UnmarkedArea
open scoped ENNReal NNReal Topology
local instance finiteSCount : SecondCountableTopology State :=
  (GPSQuad.quad_state_compact_metric (X := GPSPlane.Plane)).2.2

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]
local instance bPair : MeasurableSpace (X × FiniteMeasure (ℝ × ℝ)) := borel _
local instance bPairBorel : BorelSpace (X × FiniteMeasure (ℝ × ℝ)) := ⟨rfl⟩

set_option synthInstance.maxSize 1024 in
theorem finite_stencil_from_unmarked_annuli_schoenflies (S : SignedAreaStencil)
    (criticalState : ℕ → ArmLabels → X) (mc : ∀ n, Measurable (criticalState n))
    {R den : ℕ → ℝ} (rp : ∀ n, 0 < R n) (dp : ∀ n, 0 < den n) (grow : Tendsto R atTop atTop)
    {p : ℝ → Icc (0:ℝ) 1}
    {q C β : ℝ} (qp : 0 < q) (q1 : q ≤ 1) (C0 : 0 ≤ C) (bp : 0 < β)
    (physical : ShortcutUnitPublishedInputs p q C β) (Q : ProbabilityMeasure (X × State))
    (joint : Tendsto (fun n => physicalLabels.map (fun v =>
      (criticalState n v,labelState (R n) (p (R n)) v))) atTop (𝓝 Q))
    {k A H : ℝ} (cal : Tendsto (fun n => (R n)^armExponent * den n) atTop (𝓝 k))
    (hp : 0 < S.spacing) (root : 0 ≤ S.rootScale) (outer : 0 ≤ S.outerScale)
    (arm : 0 < S.armScale) (room : (S.rootScale+S.radiusBound)+2*S.radiusBound < 16*S.rootScale)
    (A0 : 0 ≤ A) (size : A/(2*S.spacing)+1 ≤ (S.grid:ℝ)) (hH : 2*S.spacing < H)
    (Hbound : H ≤ S.radiusBound) (Harm : H ≤ (2*S.armScale/3)/4)
    (inO : ∀ n, ∀z∈S.crop (R n), ‖scaledEquilateral (R n) z‖ ≤ A)
    (inI : ∀ n, ∀z∈S.roots (R n), ‖scaledEquilateral (R n) z‖ ≤ A)
    (area : S.V → X → FiniteMeasure (ℝ × ℝ))
    (ma : ∀ i, Measurable (fun x => (x,area i x)))
    (rot : ∀ i, ∀ n : ℕ, IdentDistrib
       (fun x => (area i x).map (rotationAbout (cartesianDeckCentre S.spacing i) n)) (area i)
       (Q.map Prod.fst : Measure X) (Q.map Prod.fst))
    (off : ∀ j : S.V × Bool, ∀ i : Fin 4, 2 ≤ i →
      let b := (if j.2 then S.rootScale else S.outerScale)/20
      linearRead (deckNormals i) (cartesianDeckCentre S.spacing j.1) ≠ -b ∧
      linearRead (deckNormals i) (cartesianDeckCentre S.spacing j.1) ≠ b)
    (native : ∀ i, Tendsto (fun n => physicalLabels.map
      (S.cartesianAnnulusRecord (criticalState n) (rp n) (dp n) i)) atTop
      (𝓝 ((Q.map Prod.fst).map (fun x => (x,area i x))))) :
    let F (x : X) (j : S.V × Bool) := (area j.1 x : Measure (ℝ × ℝ)).real (S.recordedCell j)
    ∃ r ∈ Ioo (2*S.spacing) H,
      Tendsto (fun n => S.law r (R n) (p (R n))) atTop (𝓝 (Q.map (fun u =>
        (diskEdgesLimit r S.sourceCenter S.targetCenter u.2,
          (fun i => k*F u.1 (i,false)), (fun i => k*F u.1 (i,true)))))) := by
  exact S.finite_stencil_from_unmarked_annuli criticalState mc rp dp grow
    GPSArc.physical_interior_charts_from_schoenflies qp q1 C0 bp physical Q joint
    cal hp root outer arm room A0 size hH Hbound Harm inO inI area ma rot off native

#print axioms finite_stencil_from_unmarked_annuli_schoenflies
end KiwiLean.R404.Triangular.RecordCross.SignedAreaStencil
end
