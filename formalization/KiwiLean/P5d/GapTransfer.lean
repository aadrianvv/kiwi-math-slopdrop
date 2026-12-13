import KiwiLean.P5d.MeshGap
import KiwiLean.P5d.LowerRecurrence

/-! A finite-dimensional lower certificate. Only Gaussian grid
probabilities are used: no path-event convergence at a boundary and
no conditioning on the winning chain. -/
namespace KiwiLean.P5d
open MeasureTheory Filter
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d m K : ℕ} {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)} {a p : ℝ}

def gapSurplus (B : ProbabilityMeasure (WalkPath d)) (m K : ℕ) (a : ℝ) :=
  (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real (meshGap m K (14*a)) -
  2 * (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real (endpointLarge m a)

theorem WalkIID.separated_probability (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B) (ha : 0 < a)
    (hcut : 2 * traceVariance X (P : Measure Ω) ≤ ((m:ℝ)+1) * a^2)
    (hp : p < gapSurplus B m K a) :
    ∀ᶠ L : ℕ in atTop, p ≤ (P : Measure Ω).real
      {ω | Separated (m+1) L K (Real.sqrt ((m+1)*L:ℕ)*(7*a)) (X ω)} := by
  let G := meshGap (d := d) m K (14*a)
  let A := endpointLarge (d := d) m a
  let ε := (gapSurplus B m K a - p)/4
  have he : 0 < ε := by unfold ε; linarith
  have hm : IsOpen G := meshGap_open _ _ _
  have hd : IsClosed A := endpointLarge_closed _ _
  have hc := h.fixed_mesh_clt hB m
  filter_upwards [eventually_gt_atTop 0,eventual_closed_bound hc hm.isClosed_compl he,
    eventual_closed_bound hc hd he] with L hL hg ha'
  let ν := pathLaw P X ((m+1)*L)
  let D := {ω | Separated (m+1) L K (Real.sqrt ((m+1)*L:ℕ)*(7*a)) (X ω)}
  have hsub :
      (polygonal ((m+1)*L) ∘ X) ⁻¹' (meshSample m ⁻¹' G) ⊆
        D ∪ (polygonal ((m+1)*L) ∘ X) ⁻¹' badMesh m (6*a) := by
    intro ω hw
    by_cases hbad : polygonal ((m+1)*L) (X ω) ∈ badMesh m (6*a)
    · exact Or.inr hbad
    exact Or.inl (separated_of_mesh hL ha hw hbad)
  have hh : (meshLaw m ν : Measure (Fin (m+2) → VectorD d)).real G ≤
      (P : Measure Ω).real D + (ν : Measure (WalkPath d)).real (badMesh m (6*a)) := by
    rw [meshLaw_real _ _ hm.measurableSet]
    unfold ν
    rw [pathLaw_real P h.measurable _ (hm.measurableSet.preimage
      (meshSample_continuous m).measurable),pathLaw_real P h.measurable _
        (badMesh_open _ _).measurableSet]
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have ho : (ν : Measure (WalkPath d)).real (badMesh m (6*a)) ≤
      2 * (meshLaw m ν : Measure (Fin (m+2) → VectorD d)).real A :=
    h.mesh_oscillation hL ha hcut
  change (meshLaw m ν : Measure (Fin (m+2) → VectorD d)).real Gᶜ ≤
    (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real Gᶜ + ε at hg
  rw [probReal_compl_eq_one_sub hm.measurableSet,
    probReal_compl_eq_one_sub hm.measurableSet] at hg
  have hp' : p + 4*ε =
      (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real G -
      2 * (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real A := by
    change p + 4*ε = gapSurplus B m K a
    unfold ε
    ring
  change (meshLaw m ν : Measure (Fin (m+2) → VectorD d)).real A ≤
    (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real A + ε at ha'
  change p ≤ (P : Measure Ω).real D
  linarith only [hg,ha',hh,ho,hp',he]

theorem WalkIID.gap_mean (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B) {J : ℕ} (hJ : 0 < J)
    (ha : 0 < a) (hcut : 2 * traceVariance X (P : Measure Ω) ≤ ((m:ℝ)+1) * a^2)
    (hp : p + ((m:ℝ)+1) * (3/4:ℝ)^J < gapSurplus B m K a) :
    ∀ᶠ i : ℕ in atTop, p * K * (wordMean strictLis X (P : Measure Ω) i / 2) ≤
      wordMean strictLis X (P : Measure Ω) ((m+1)*(J*i)) := by
  have ht : Tendsto (fun i : ℕ ↦ J*i) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ Nat.le_mul_of_pos_left i hJ) tendsto_id
  filter_upwards [eventually_gt_atTop 0,ht.eventually (h.separated_probability hB ha hcut hp)]
    with i hi hsep
  have hh := h.strict_recurrence (j := J) hi hsep
  rwa [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hh

#print axioms WalkIID.separated_probability
#print axioms WalkIID.gap_mean
end
end KiwiLean.P5d
