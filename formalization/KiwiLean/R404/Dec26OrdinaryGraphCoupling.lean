import KiwiLean.R404.Dec26OrdinaryGraphModulus
import KiwiLean.R404.Dec23ClosedTestIntersections
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! A weak graph-law theorem can be used in a pre-existing coupling, not
just in the Skorokhod coupling in which it was proved. The observation
is only Borel, not assumed a.s. continuous. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryGraph
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
variable {Ω E Y : Type*} [MeasurableSpace Ω] [MetricSpace E] [MetricSpace Y]
    [MeasurableSpace E] [MeasurableSpace Y] [BorelSpace E] [BorelSpace Y]
    [SecondCountableTopology E] [SecondCountableTopology Y]

omit [SecondCountableTopology E] in
theorem coupled_from_graph (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → E × Y) (T : Ω → E × Y)
    (p : ℕ → ProbabilityMeasure (E × Y)) (q : ProbabilityMeasure (E × Y))
    (cp : ∀ n, MeasurePreserving (Z n) μ (p n : Measure (E × Y)))
    (cq : MeasurePreserving T μ (q : Measure (E × Y)))
    (weak : Tendsto p atTop (𝓝 q))
    (first : TendstoInMeasure μ (fun n x => (Z n x).1) atTop (fun x => (T x).1))
    (core : ∀ a : ℝ, 0 < a → ∃ K : Set (E × Y), IsCompact K ∧
      (∀ u ∈ K, ∀ v ∈ K, u.1 = v.1 → u.2 = v.2) ∧ (q : Measure (E × Y)).real Kᶜ < a) :
    TendstoInMeasure μ (fun n x => (Z n x).2) atTop (fun x => (T x).2) := by
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro ε ep
  apply tendsto_order.mpr
  constructor
  · intro l below
    exact Eventually.of_forall (fun n => lt_of_lt_of_le below measureReal_nonneg)
  · intro a ap
    have ap4 : 0 < a/4 := by positivity
    obtain ⟨K,kc,fn,small⟩ := core _ ap4
    obtain ⟨r,rp,read⟩ := tube_reads kc fn ep
    let B : Set (E × Y) := (thickening r K)ᶜ
    have cb : IsClosed B := isOpen_thickening.isClosed_compl
    have price : (q : Measure (E × Y)).real B < a/4 :=
      (measureReal_mono (compl_subset_compl.mpr (self_subset_thickening rp K))).trans_lt small
    have low := KiwiLean.R404.ClosedObservation.closed_upper weak cb price
    have high := (tendstoInMeasure_iff_measureReal_dist.mp first r rp).eventually (eventually_lt_nhds ap4)
    filter_upwards [low,high] with n good bad
    let A : Set Ω := {x | r ≤ dist (Z n x).1 (T x).1}
    have cover : {x | ε ≤ dist (Z n x).2 (T x).2} ⊆ (T ⁻¹' Kᶜ ∪ Z n ⁻¹' B) ∪ A := by
      intro x hx
      by_contra outside
      have hk : T x ∈ K := by
        by_contra no
        exact outside (Or.inl (Or.inl no))
      have ht : Z n x ∈ thickening r K := by
        by_contra no
        exact outside (Or.inl (Or.inr no))
      have hd : dist (Z n x).1 (T x).1 < r := lt_of_not_ge (fun no => outside (Or.inr no))
      change ε ≤ dist (Z n x).2 (T x).2 at hx
      have near := read (T x) hk (Z n x) ht (show dist (T x).1 (Z n x).1 < r by simpa only [dist_comm (T x).1] using hd)
      rw [dist_comm (T x).2] at near
      exact hx.not_gt near
    have c0 := measureReal_mono (μ := μ) cover
    have c1 := measureReal_union_le (μ := μ) (T ⁻¹' Kᶜ ∪ Z n ⁻¹' B) A
    have c2 := measureReal_union_le (μ := μ) (T ⁻¹' Kᶜ) (Z n ⁻¹' B)
    rw [cq.measureReal_preimage kc.isClosed.measurableSet.compl.nullMeasurableSet,
        (cp n).measureReal_preimage cb.measurableSet.nullMeasurableSet] at c2
    change μ.real A < a/4 at bad
    linarith only [c0,c1,c2,small,good,bad,ap]

/-- Every Borel graph under a limiting probability on a Polish product
has compact full-law pieces of the precise kind needed above. -/
theorem borel_graph_core [CompleteSpace E] [CompleteSpace Y]
    (q : ProbabilityMeasure (E × Y)) (g : E → Y) (mg : Measurable g)
    (law : ∀ᵐ z ∂(q : Measure (E × Y)), z.2 = g z.1) {a : ℝ} (pos : 0 < a) :
    ∃ K : Set (E × Y), IsCompact K ∧
      (∀ u ∈ K, ∀ v ∈ K, u.1 = v.1 → u.2 = v.2) ∧ (q : Measure (E × Y)).real Kᶜ < a := by
  let G : Set (E × Y) := {z | z.2 = g z.1}
  have gm : MeasurableSet G := measurableSet_eq_fun measurable_snd (mg.comp measurable_fst)
  obtain ⟨K,kg,kc,small⟩ := gm.exists_isCompact_sdiff_lt (measure_ne_top (q : Measure (E × Y)) G) (ENNReal.ofReal_pos.mpr pos).ne'
  have eq : Kᶜ =ᵐ[(q : Measure (E × Y))] G \ K := by
    filter_upwards [law] with z hz
    apply propext
    change (z ∉ K) ↔ z ∈ G ∧ z ∉ K
    exact ⟨fun h => ⟨hz,h⟩,And.right⟩
  refine ⟨K,kc,?_,?_⟩
  · intro u hu v hv h
    have ueq : u.2 = g u.1 := kg hu
    have veq : v.2 = g v.1 := kg hv
    exact ueq.trans ((congrArg g h).trans veq.symm)
  · change ((q : Measure (E × Y)) Kᶜ).toReal < a
    rw [measure_congr eq]
    exact ENNReal.toReal_lt_of_lt_ofReal small

#print axioms coupled_from_graph
#print axioms borel_graph_core
end KiwiLean.R404.OrdinaryGraph
end


