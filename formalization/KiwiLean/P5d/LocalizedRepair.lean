import KiwiLean.P5d.CoupledMean
import KiwiLean.P5d.RepairArray
import KiwiLean.P5d.GaussianExcursion

/-! Any finite independent coefficient representation with sparse
observation supports gives the shear comparison from a one-coordinate
density inequality. The Haar representation is the intended example. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section

variable {E I Ω : Type} [MeasurableSpace E] [Fintype I] [MeasurableSpace Ω]
    {ν μ : Measure E} {s : ℝ} {m d : ℕ} {B : ProbabilityMeasure (WalkPath d)}
    {P : ProbabilityMeasure Ω} {X : Ω → ℕ → VectorD d}

structure GridCoding (B : ProbabilityMeasure (WalkPath d)) (m : ℕ) (s : ℝ)
    (I : Type) [Fintype I] (μ ν : Measure E) where
  encode : WalkPath d → I → E
  encode_meas : Measurable encode
  encode_map : (B : Measure (WalkPath d)).map encode = Measure.pi (fun _ : I ↦ ν)
  decode : (I → E) → ℕ → VectorD d
  decode_meas : Measurable decode
  decode_map : (Measure.pi (fun _ : I ↦ μ)).map decode =
    (B : Measure (WalkPath d)).map (gridWord (Nat.succ_pos m))
  support : ℕ → Finset I
  locality : ∀ i < m+1, ∀ z w, (∀ j ∈ support i, z j = w j) →
    walk (decode z) i = walk (decode w) i
  sheared : ∀ f, ∃ t, ∀ i < m+1,
    walk (decode (encode f)) i = t + shear s (starts (m+1) f i)

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

theorem GridCoding.survival (C : GridCoding B m s I μ ν) {G : Set E} {c : ℝ≥0}
    (hg : MeasurableSet G) (hc : c < 1) (hdom : c • ν.restrict G ≤ μ)
    (hsize : ∀ i < m+1, ((C.support i).card:ℝ)*(1-(c:ℝ)) ≤ 1/2)
    (hm : Measurable (gridWord (d := d) (Nat.succ_pos m))) :
    ∃ (ρ : ProbabilityMeasure (I → Bool × E))
      (Y : WalkPath d × (I → Bool × E) → ℕ → VectorD d),
      Measurable Y ∧ IdentDistrib Y (gridWord (Nat.succ_pos m))
        ((B : Measure (WalkPath d)).prod (ρ : Measure (I → Bool × E))) (B : Measure (WalkPath d)) ∧
      (B : Measure (WalkPath d)).real
        {f | ¬Retains (m+1) s (ρ : Measure (I → Bool × E)) Y f} ≤
        Fintype.card I * ν.real Gᶜ := by
  obtain ⟨ξ,hξ,hr⟩ := repair_law hg hc hdom
  let ρ := Measure.pi (fun _ : I ↦ (ξ : Measure (Bool × E)))
  let Z := Prod.map C.encode (id : (I → Bool × E) → _)
  let Y := C.decode ∘ arrayRepair G ∘ Z
  let η' := (B : Measure (WalkPath d))
  have hz : Measurable Z := C.encode_meas.prodMap measurable_id
  have hy : Measurable Y := C.decode_meas.comp ((arrayRepair_measurable hg).comp hz)
  have he : (η'.prod ρ).map Z =
      (Measure.pi (fun _ : I ↦ ν)).prod ρ := by
    unfold Z
    rw [← Measure.map_prod_map _ _ C.encode_meas measurable_id,Measure.map_id]
    exact congrArg (fun η : Measure (I → E) ↦ η.prod ρ) C.encode_map
  refine ⟨⟨ρ,inferInstance⟩,Y,hy,⟨hy.aemeasurable,hm.aemeasurable,?_⟩,?_⟩
  · change (η'.prod ρ).map Y = _
    unfold Y
    rw [← Measure.map_map C.decode_meas ((arrayRepair_measurable hg).comp hz),
      ← Measure.map_map (arrayRepair_measurable hg) hz,he]
    unfold ρ
    rw [arrayRepair_law hg hr,C.decode_map]
  · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (source_exception C.encode_meas C.encode_map hg)
    intro f hf hgood
    obtain ⟨t,ht⟩ := C.sheared f
    apply hf
    refine ⟨t,fun i hi ↦ ?_⟩
    refine array_survival hξ hgood (C.support i) (hsize i hi) ?_
    intro w hw
    exact (C.locality i hi _ _ hw).trans (ht i hi)

theorem GridCoding.comparison (C : GridCoding B m s I μ ν) {G : Set E} {c : ℝ≥0}
    (hg : MeasurableSet G) (hc : c < 1) (hdom : c • ν.restrict G ≤ μ)
    (hsize : ∀ i < m+1, ((C.support i).card:ℝ)*(1-(c:ℝ)) ≤ 1/2)
    (h : WalkIID X (P : Measure Ω)) (hB : BrownianMesh X (P : Measure Ω) B)
    {k u : ℕ} (hm : m+1 = 2^k) (hu : 0 < u)
    {D a g : ℝ} (ha : 0 < a) (hs : 0 < s) (hd : 0 ≤ D)
    (hcut : 2 * traceVariance X (P : Measure Ω) ≤ ((m:ℝ)+1) * a^2)
    (hgap : g ≤ s*(D-2*(6*a)*((d:ℝ)+1))-2*(6*a))
    (hr : 2 * returnMass (m+1) (2*D) (gridWord (Nat.succ_pos m))
      (B : Measure (WalkPath d)) ≤ u) (j : ℕ) :
    cellMean (m+1) B ≤ 2*((j*u:ℕ):ℝ)*gapMean B m g + (
      Fintype.card I * ν.real Gᶜ +
      2 * (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real (endpointLarge m a) +
      ((m:ℝ)+1) * (1/2:ℝ)^j) * ((m:ℝ)+1) := by
  have hi := hB.grid_iid (Nat.succ_pos m)
  obtain ⟨ρ,Y,hy,hlaw,hq⟩ := C.survival hg hc hdom hsize hi.measurable
  have hh := coupled_mean (L := j*u) hy hi.measurable hlaw (by positivity) hs hd hgap
  have hb := h.brownian_oscillation hB hm ha hcut
  have ho := hi.occupation_tail hu hr j
  rw [Nat.cast_succ] at ho
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add hq hb) ho) (by positivity)))

#print axioms GridCoding.survival
#print axioms GridCoding.comparison
end
end KiwiLean.P5d
