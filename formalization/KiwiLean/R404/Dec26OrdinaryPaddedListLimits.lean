import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Compactness and finiteness of actual macroscopic cluster lists do
not require a CLE scaling-limit assumption. An event about ANY slot
beyond a cutoff is open in the product topology, with no union factor
and no independence. The theorem does not identify a unique limit. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryListLimit
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology

variable {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

def late (pad:Y) (m:ℕ) : Set (ℕ→Y) := {z | ∃ j≥m,z j≠pad}

omit [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem late_open (pad:Y) (m:ℕ) : IsOpen (late pad m) := by
  have eq : late pad m=⋃j:ℕ, ⋃(_h:m≤j), (fun z:ℕ→Y => z j) ⁻¹' ({pad}ᶜ : Set Y) := by
    ext z; simp [late]
  rw [eq]
  exact isOpen_iUnion (fun j=>isOpen_iUnion fun _=>(isClosed_singleton.isOpen_compl.preimage (continuous_apply j)))

theorem compact_sequence_laws (P:ℕ→ProbabilityMeasure (ℕ→Y)) {B:Set Y} (hc:IsCompact B)
    (supported : ∀ n, (P n:Measure (ℕ→Y)) {z|∀j,z j∈B}ᶜ=0) :
    ∃ (Q:ProbabilityMeasure (ℕ→Y)) (k:ℕ→ℕ), StrictMono k ∧ Tendsto (P ∘ k) atTop (𝓝 Q) := by
  let S : Set (ℕ→Y) := {z|∀ j,z j∈B}
  have compact : IsCompact S := by
    have eq : S=Set.pi univ (fun _=>B) := by ext z;simp [S,Set.mem_pi]
    rw [eq]
    exact isCompact_univ_pi (fun _=>hc)
  let A : Set (ProbabilityMeasure (ℕ→Y)) := {q|∀ _j:ℕ,q Sᶜ ≤ 0}
  have ca : IsCompact A :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le (u:=fun _=>0)
      tendsto_const_nhds (K:=fun _=>S) (fun _=>compact) (Or.inr monotone_const)
  have incl (n) : P n∈A := by
    intro j
    have hs : (P n:Measure (ℕ→Y)) Sᶜ=0 := supported n
    change ((P n:Measure (ℕ→Y)) Sᶜ).toNNReal ≤ 0
    rw [hs,ENNReal.toNNReal_zero]
  obtain ⟨q,_,k,hk,h⟩:=ca.tendsto_subseq incl
  exact ⟨q,k,hk,h⟩

theorem finite_at_limit (pad:Y) (H:ℕ) (Q:ProbabilityMeasure (ℕ→Y)) (P:ℕ→ProbabilityMeasure (ℕ→Y))
    (lim : Tendsto P atTop (𝓝 Q))
    (cap : ∀ k:ℕ, ∀ᶠ n in atTop,(P n:Measure (ℕ→Y)) (late pad (H*k)) ≤ ENNReal.ofReal ((H:ℝ)*(1/2:ℝ)^k)) :
    (∀ k:ℕ,(Q:Measure (ℕ→Y)) (late pad (H*k)) ≤ ENNReal.ofReal ((H:ℝ)*(1/2:ℝ)^k)) ∧
    ∀ᵐ z ∂(Q:Measure (ℕ→Y)), ∀ᶠ j in atTop,z j=pad := by
  have pay k := (ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim (late_open pad (H*k))).trans
    (liminf_le_of_frequently_le' (cap k).frequently)
  refine ⟨pay,?_⟩
  apply ae_iff.mpr
  apply nonpos_iff_eq_zero.mp
  have lim0 : Tendsto (fun k:ℕ=>ENNReal.ofReal ((H:ℝ)*(1/2:ℝ)^k)) atTop (𝓝 0) := by
    have base := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
    simpa only [mul_zero, ENNReal.ofReal_zero,Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (base.const_mul (H:ℝ))
  apply ge_of_tendsto' lim0
  intro k
  apply (measure_mono ?_).trans (pay k)
  intro z hz
  change ¬(∀ᶠ j in atTop,z j=pad) at hz
  by_contra miss
  apply hz
  filter_upwards [eventually_ge_atTop (H*k)] with j hj
  by_contra h
  exact miss ⟨j,hj,h⟩

#print axioms compact_sequence_laws
#print axioms finite_at_limit
end KiwiLean.R404.OrdinaryListLimit
end

