import KiwiLean.R007.OrdinarySumThreshold
import KiwiLean.R007.OrdinaryJointIntegerCaps

/-! Exact integration of the independent Gaussian sum mark after the
entrance packet has been fixed. The difference field is left intact. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

theorem scalar_mark_export {X Y U V : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure X) [IsFiniteMeasure μ] (P : Measure Y) [IsProbabilityMeasure P]
    (ν : Measure U) [IsProbabilityMeasure ν] (W : Measure V) [IsProbabilityMeasure W]
    (f : Y → U) (g : Y → ℝ)
    (law : MeasurePreserving (fun z => (f z,g z)) P (ν.prod (gaussianReal 0 1)))
    {B : Set ((X × U) × V)} (mb : MeasurableSet B) {D : Set ℝ} (md : MeasurableSet D) :
    let Q := (μ.prod P).prod W
    let A := {z : (X × Y) × V | ((z.1.1,f z.1.2),z.2) ∈ B}
    Q.real (A ∩ {z | g z.1.2 ∈ D}) = Q.real A * (gaussianReal 0 1).real D := by
  intro Q A
  let G := gaussianReal 0 1
  let F := fun z : (X × Y) × V => (((z.1.1,f z.1.2),z.2),g z.1.2)
  have L : MeasurePreserving F Q (((μ.prod ν).prod W).prod G) := by
    have H := (measurePreserving_prodAssoc μ ν G).symm.comp ((MeasurePreserving.id μ).prod law)
    have S : MeasurePreserving Prod.swap (G.prod W) (W.prod G) := Measure.measurePreserving_swap
    have T := (measurePreserving_prodAssoc (μ.prod ν) G W).comp (H.prod (MeasurePreserving.id W))
    exact (measurePreserving_prodAssoc (μ.prod ν) W G).symm.comp
      (((MeasurePreserving.id (μ.prod ν)).prod S).comp T)
  have left : A ∩ {z : (X × Y) × V | g z.1.2 ∈ D} = F ⁻¹' (B ×ˢ D) := rfl
  have right : A = F ⁻¹' (B ×ˢ univ) := by ext z; simp [F,A]
  rw [left,right,L.measureReal_preimage (mb.prod md).nullMeasurableSet,
    L.measureReal_preimage (mb.prod MeasurableSet.univ).nullMeasurableSet,
    measureReal_prod_prod,measureReal_prod_prod,probReal_univ,mul_one]

def sumTailPrice (θ s : ℝ) : ℝ :=
  (gaussianReal 0 1).real {u | s ≤ sumAmplitude θ * u}

theorem sum_price_exact {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {m j K : ℕ} (big : (2^j)^2 ≤ m) (kp : 0 < K) {M : ℝ} (pos : 0 < ‖sumTail m M‖)
    (μ : Measure Ω) [IsFiniteMeasure μ] {D : Set (Ω × Ω)} (md : MeasurableSet D) (θ s : ℝ) :
    let Q := (((μ.prod P).prod P).prod (permanentUniforms m))
    let B := (entranceData J big ⁻¹' ordinaryEntranceMark j kp) ∩
      {z : PermanentSample Ω m | z.1.1 ∈ D}
    Q.real (B ∩ {z | s ≤ sumAmplitude θ * J (sumUnit m M) z.1.2}) =
      Q.real B * sumTailPrice θ s := by
  intro Q B
  let f := sheetRead J (entranceLoad j)
  let H := fun z : ((Ω × Ω) × (EntranceCellIndex j → ℝ)) ×
      (PacketIndex m → unitInterval × unitInterval) =>
    ((f z.1.1.1, z.1.2),fun i => z.2 (entranceIndex big i))
  have fm : Measurable f := Measurable.of_eval (fun _ => eval_meas J _)
  have hm : Measurable H := by unfold H; fun_prop
  have early : 2^j ≤ sumStart m + 1 := by
    have e := Nat.le_sqrt'.mpr big
    have r := Nat.sqrt_le_self m
    unfold sumStart
    omega
  have L := sum_unit_law law pos early
  have : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff fm.aemeasurable).mpr
    inferInstance
  exact scalar_mark_export (μ.prod P) P (P.map f) (permanentUniforms m) f
    (⇑(J (sumUnit m M))) L
    (((ordinary_entrance_mark_meas j kp).preimage hm).inter
      (md.preimage (measurable_fst.comp measurable_fst)))
    (D := {u | s ≤ sumAmplitude θ * u})
    (measurableSet_le measurable_const (measurable_const.mul measurable_id))

#print axioms sum_price_exact
end KiwiLean.R007.Gaussian
