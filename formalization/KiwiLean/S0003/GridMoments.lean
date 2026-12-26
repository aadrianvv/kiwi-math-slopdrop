import KiwiLean.S0003.Bonferroni
import KiwiLean.S0003.Representatives
import Mathlib.Data.Finset.Powerset
/-! Full finite-binomial expansion on genuine samples. Joint representative
probabilities, not products of single-site probabilities, feed the limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Finset Filter MeasureTheory Set
open scoped Topology

def cellCount {I Ω : Type*} (s : Finset I) (E : I → Set Ω) (z : Ω) : ℕ := by
  classical
  exact (s.filter fun i => z ∈ E i).card

def jointEvent {I Ω : Type*} (E : I → Set Ω) (t : Finset I) : Set Ω := ⋂ i∈t,E i

theorem jointEvent_meas {I Ω : Type*} [MeasurableSpace Ω] {E : I → Set Ω}
    (t : Finset I) (h : ∀ i∈t,MeasurableSet (E i)) : MeasurableSet (jointEvent E t) :=
  Finset.measurableSet_biInter t h

theorem genuine_count_choose {I Ω : Type*} (s : Finset I) (E : I → Set Ω) (k : ℕ) (z : Ω) :
    ((cellCount s E z).choose k : ℝ) =
    ∑ t∈s.powersetCard k, (jointEvent E t).indicator (fun _ : Ω => (1:ℝ)) z := by
  classical
  let a := s.filter fun i => z ∈ E i
  have eq : a.powersetCard k = (s.powersetCard k).filter (fun t => z∈jointEvent E t) := by
    ext t
    simp only [mem_powersetCard,mem_filter,jointEvent,Set.mem_iInter]
    constructor
    · rintro ⟨ta,tk⟩
      exact ⟨⟨fun i hi => (mem_filter.mp (ta hi)).1,tk⟩,fun i hi => (mem_filter.mp (ta hi)).2⟩
    · rintro ⟨⟨ts,tk⟩,g⟩
      exact ⟨fun i hi => mem_filter.mpr ⟨ts hi,g i hi⟩,tk⟩
  change (a.card.choose k : ℝ) = _
  rw [←card_powersetCard k a,eq]
  simp only [Set.indicator_apply,Finset.sum_boole]

theorem cellCount_measurable {I Ω : Type*} [MeasurableSpace Ω] (s : Finset I) (E : I → Set Ω)
    (h : ∀ i∈s, MeasurableSet (E i)) : Measurable (cellCount s E) := by
  classical
  have eq : cellCount s E = fun z => ∑i∈s,(E i).indicator (fun _ : Ω => (1:ℕ)) z := by
    funext z;simp only [cellCount,Set.indicator_apply,Finset.sum_boole,Nat.cast_id]
  rw [eq]
  exact Finset.measurable_fun_sum _ (fun i hi => measurable_const.indicator (h i hi))

theorem genuine_joint_moment {I Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Finset I) (E : I → Set Ω) (h : ∀i∈s,MeasurableSet (E i)) (k : ℕ) :
    Integrable (fun z => ((cellCount s E z).choose k : ℝ)) μ ∧
    binomMoment μ (cellCount s E) k = ∑t∈s.powersetCard k, μ.real (jointEvent E t) := by
  classical
  have eq := funext (genuine_count_choose s E k)
  have jm t (ht:t∈s.powersetCard k) := jointEvent_meas t (fun i hi => h i ((mem_powersetCard.mp ht).1 hi))
  have hi t (ht:t∈s.powersetCard k) : Integrable ((jointEvent E t).indicator (fun _ : Ω => (1:ℝ))) μ :=
    (integrable_const 1).indicator (jm t ht)
  constructor
  · rw [eq]; exact integrable_finsetSum _ hi
  · unfold binomMoment
    rw [eq,integral_finsetSum _ hi]
    apply Finset.sum_congr rfl
    intro t ht
    simpa only [smul_eq_mul,mul_one] using (integral_indicator_const (μ:=μ) (1:ℝ) (jm t ht))

/-- If every fixed sum of true simultaneous probabilities tends to the
corresponding Poisson binomial moment, the chance of no representatives converges.
The spaces, finite label sets, and the initial law can all depend on the index. -/
theorem genuine_joint_void_limit {ι : Type*} (F : Filter ι)
    {I Ω : ι → Type*} [∀i,MeasurableSpace (Ω i)] (μ : ∀i,Measure (Ω i))
    [∀i, IsFiniteMeasure (μ i)] (s : ∀i,Finset (I i)) (E : ∀i,I i → Set (Ω i))
    (meas : ∀i j,j∈s i → MeasurableSet (E i j)) (a : ℝ)
    (mom : ∀k,Tendsto (fun i => ∑ t ∈ (s i).powersetCard k, (μ i).real (jointEvent (E i) t)) F
      (𝓝 (a^k / k.factorial))) :
    Tendsto (fun i => (μ i).real {z | cellCount (s i) (E i) z = 0}) F (𝓝 (Real.exp (-a))) := by
  let N := fun i => cellCount (s i) (E i)
  apply poisson_void_of_binom_moments F _ (fun i k => binomMoment (μ i) (N i) k) a
  · intro k
    exact (mom k).congr (fun i => (genuine_joint_moment (μ i) (s i) (E i) (meas i) k).2.symm)
  · intro i k
    exact genuine_bonferroni (μ i) (N i) (cellCount_measurable _ _ (meas i))
      (fun j => (genuine_joint_moment (μ i) (s i) (E i) (meas i) j).1) k

#print axioms genuine_joint_moment
#print axioms genuine_joint_void_limit
end KiwiLean.S0003
