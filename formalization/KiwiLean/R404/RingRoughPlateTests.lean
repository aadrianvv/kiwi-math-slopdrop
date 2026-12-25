import KiwiLean.R404.RingRoughPlateCoupling
import KiwiLean.R404.Dec25CorridorOpenArmPrices

/-! The two inputs to the component comparison are now independent
statements on a common coupling. The annuli are selected by the
centred fixed-arm criterion. The separate padded guards and spans
require no ring parameters at all. -/

noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom Seam.Arms
open scoped Topology Classical

theorem painted_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (G : ℕ → Ω → Config) (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    {k : ℕ} {e γ ρ δ η p : ℝ} {S : Finset Index} {B : Finset Site} {y : Tuple k}
    (gp : 0 < γ) (pos : 0 < ρ) (dist : Pairwise fun a b => 7*ρ < γ*dist (y a) (y b))
    (cond : eventCauchy μ (fun n => G n ⁻¹' tupleRings γ ρ η y n))
    (floor : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ Bridge.mass (tupleRings γ ρ η y n))
    (pad : ∀ σ, ∀ i ∈ S, eventCauchy μ (fun n => G n ⁻¹' singleGuard γ δ p B y σ i n))
    (span : ∀ σ j, eventCauchy μ (fun n => G n ⁻¹' singleSpan e γ δ y σ j n)) :
    ∃ v, Tendsto (ringCount e γ ρ δ η S B y p) atTop (𝓝 v) := by
  obtain ⟨m,base⟩ := eventCauchy_has_mass μ cond
  have den : Tendsto (fun n => Bridge.mass (tupleRings γ ρ η y n)) atTop (𝓝 m) :=
    base.congr fun n => (law n).measureReal_preimage (tuple_ring_measurable ..).nullMeasurableSet
  obtain ⟨c,cp,low⟩ := floor
  have mp : 0 < m := cp.trans_le (ge_of_tendsto den low)
  choose v price using fun σ => one_pattern_limit μ G law cond σ (pad σ) (span σ)
  have pay := (tendsto_finsetSum Finset.univ (fun σ _ => price σ)).const_mul ((1/2:ℝ)^k)
  have num : Tendsto (jointCount e γ ρ δ η S B y p) atTop (𝓝 ((1/2:ℝ)^k * ∑ σ, v σ)) :=
    pay.congr' ((tuple_average gp pos dist η e δ S B p).mono fun _ eq => eq.symm)
  exact ⟨_,num.div den mp.ne'⟩

def SeparatePlateReads {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : ℕ → Ω → Config) (e : ℝ) : Prop :=
  ∀ S : Finset Index, ∃ᶠ γ in 𝓝[>] (0:ℝ), ∀ (B : Finset Site) (k : ℕ),
    ∀ t u : ℚ, 0 < t → t < u → u < 1 → ∀ᵐ y : Tuple k, Function.Injective y →
      ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ p ∈ Icc (t:ℝ) (u:ℝ),
        (∀ σ, ∀ i ∈ S, eventCauchy μ (fun n => G n ⁻¹' singleGuard γ δ p B y σ i n)) ∧
        ∀ σ j, eventCauchy μ (fun n => G n ⁻¹' singleSpan e γ δ y σ j n)

open DiskThreshold GPSBoundary in
theorem rings_of_separate_plates [TopologicalSpace.MetrizableSpace Bound]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (charts : DomainCharts) (G : ℕ → Ω → Config)
    (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    (Z : Ω → Bound) (ms : Measurable Z)
    (conv : ∀ᵐ ω ∂μ, Tendsto (fun n => boundaryFullEncode (meshRadius n) (mesh_pos n) (G n ω))
      atTop (𝓝 (Z ω)))
    (arms : ∀ ρ η : ℝ, 0 < η → 2*η < ρ →
      ∃ U : Set Bound, MeasurableSet U ∧
        (∀ᵐ ω ∂μ, Z ω ∈ U → ∀ᶠ n in atTop, G n ω ∈ centeredArmRead (meshRadius n) ρ η) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
          (siteLaw critical).real (centeredArmRead (meshRadius n) ρ η) ≤ (μ.map Z).real U + ε)
    {e : ℝ} (ep : 0 < e) (input : SeparatePlateReads μ G e) : RingTests e := by
  intro S
  refine ((input S).and_eventually self_mem_nhdsWithin).mono ?_
  rintro γ ⟨test,gp⟩ B k t u tp tu u1
  filter_upwards [test B k t u tp tu u1] with y observe
  intro inj
  have pos : 0 < γ := gp
  obtain ⟨ρ,rp,rs,apart,origin⟩ := ranked_conditioning_from_open_arm_prices μ charts G law
    meshRadius mesh_pos mesh_big Z ms conv arms ep pos y inj
  refine ⟨ρ,rp,rs.le,apart,?_⟩
  intro ε hp
  refine (observe inj).mono ?_
  rintro δ ⟨p,mid,pad,span⟩
  refine origin.mono ?_
  rintro η ⟨_,_,cond,floor⟩
  exact component_compare hp (by exact_mod_cast tp) (by exact_mod_cast u1) mid
    (painted_limit μ G law pos rp apart cond floor pad span)

#print axioms painted_limit
#print axioms rings_of_separate_plates
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
