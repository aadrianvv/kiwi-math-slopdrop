import KiwiLean.P5a.CrossingMoments
import KiwiLean.P5a.CrossingHits

/-! Local-to-global transfer through crossing windows. The local
hypotheses refer only to single-hit and two-hit probabilities. -/
namespace KiwiLean.P5a.Crossing
open MeasureTheory ProbabilityTheory Filter Finset
noncomputable section

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} {X : ℕ → Ω → ℝ}
  {a b d c A L : ℝ} {n k : ℕ}

/-- An event E i r says that crossing i is retained and its r-th
trial hits the designated spatial bin before the crossing ends.
The first moment is an explicit sum of event probabilities. -/
structure Scheme (ν : Measure Ξ) (X : ℕ → Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) (L a b d c A : ℝ) where
  Z : Ξ → ℕ → ℝ
  law : IdentDistrib Z (sample X) ν μ
  N : ℕ
  T : ℕ
  pos : 0 < T
  E : ℕ → ℕ → Set Ξ
  meas : ∀ i < N, ∀ r < T, MeasurableSet (E i r)
  τ : Ξ → ℕ
  ht : Integrable (fun ω ↦ (τ ω : ℝ)) ν
  clock : (∫ ω, (τ ω : ℝ) ∂ν) ≤ c * n
  first : a * L ≤ ∑ i ∈ range N, ∑ r ∈ range T, ν.real (E i r)
  upper : (∑ i ∈ range N, ∑ r ∈ range T, ν.real (E i r)) ≤ b * L
  joint : ∀ i < N, ∀ r s, r < s → s < T →
    ν.real (E i r ∩ E i s) ≤ A / Real.sqrt (T:ℝ) * ν.real (E i r) * lag r s
  slots : ∀ᵐ ω ∂ν, ∃ (S : Finset ℕ) (t : ℕ → ℕ → ℕ), (S.card : ℝ) ≤ d*L ∧
    (∀ i < N, ∀ r < T, ω ∈ E i r → i ∈ S ∧ t i r < τ ω) ∧
    ∀ i j, i < j → j < N → ∀ r < T, ∀ s < T, ω ∈ E i r → ω ∈ E j s →
      t i r < t j s ∧ walk (Z ω) (t i r) ≤ walk (Z ω) (t j s)

theorem Scheme.packing (e : Scheme ν X μ n L a b d c A) :
    ∀ᵐ ω ∂ν, Packing (e.Z ω) (fun i ↦ hits (e.E i) e.T ω) e.N (e.τ ω) (d*L) := by
  classical
  filter_upwards [e.slots] with ω hw
  obtain ⟨S,t,hS,ht,ho⟩ := hw
  have he (i : ℕ) : ∃ r : ℕ, hits (e.E i) e.T ω ≠ 0 → r < e.T ∧ ω ∈ e.E i r := by
    by_cases h : ∃ r < e.T, ω ∈ e.E i r
    · obtain ⟨r,hr,hω⟩ := h
      exact ⟨r,fun _ ↦ ⟨hr,hω⟩⟩
    push Not at h
    exact ⟨0,fun hne ↦ (hne (sum_eq_zero fun j hj ↦
      Set.indicator_of_notMem (h j (mem_range.mp hj)) _)).elim⟩
  choose r hr using he
  constructor
  · refine ⟨fun i ↦ t i (r i),?_,?_⟩
    · exact fun i hi h ↦ (ht i hi _ (hr i h).1 (hr i h).2).2
    · exact fun i j hij hj hi' hj' ↦
        ho i j hij hj _ (hr i hi').1 _ (hr j hj').1 (hr i hi').2 (hr j hj').2
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hS
    intro i hi
    obtain ⟨hi',hne⟩ := mem_filter.mp hi
    exact (ht i (mem_range.mp hi') _ (hr i hne).1 (hr i hne).2).1

def Scheme.estimate [IsFiniteMeasure ν] (e : Scheme ν X μ n L a b d c A)
    (ha : 0 ≤ A) : Estimate ν X μ n L a ((1+4*A)*b) d c := by
  have hi (i) (hi : i ∈ range e.N) : Integrable (hits (e.E i) e.T) ν :=
    (hits_first (e.meas i (mem_range.mp hi))).1
  have hj (i) (hi : i ∈ range e.N) :
      Integrable (fun ω ↦ hits (e.E i) e.T ω ^ 2) ν :=
    (hits_pair (e.meas i (mem_range.mp hi))).1
  refine ⟨e.Z,e.law,e.N,e.τ,(fun ω i ↦ hits (e.E i) e.T ω),e.packing,
    integrable_finsetSum _ hi,integrable_finsetSum _ hj,e.ht,?_,?_,e.clock⟩
  · rw [integral_finsetSum _ hi]
    refine e.first.trans_eq (sum_congr rfl fun i h ↦ ?_)
    exact (hits_first (e.meas i (mem_range.mp h))).2.symm
  · rw [integral_finsetSum _ hj,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e.upper (by positivity : 0 ≤ 1+4*A))
    rw [mul_sum]
    exact sum_le_sum fun i hi' ↦ hits_second (e.meas i (mem_range.mp hi')) e.pos ha
      (e.joint i (mem_range.mp hi'))

/-- Sufficient local first-moment input with an averaged discard budget.
Here wᵢ is the selection mass and vᵢ bounds the mass lost to the cost
cutoff. The local inequalities have already been averaged over the signs. -/
theorem first_from_budget {N T : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (w v : ℕ → ℝ) (E : ℕ → ℕ → Set Ξ)
    (hw : (∑ i ∈ range N, w i) ≤ b*L)
    (hs : a*L ≤ (∑ i ∈ range N, w i) - ∑ i ∈ range N, v i)
    (hl : ∀ i < N, p * (w i - v i) ≤ ∑ r ∈ range T, ν.real (E i r))
    (hu : ∀ i < N, (∑ r ∈ range T, ν.real (E i r)) ≤ q * w i) :
    (p*a)*L ≤ (∑ i ∈ range N, ∑ r ∈ range T, ν.real (E i r)) ∧
    (∑ i ∈ range N, ∑ r ∈ range T, ν.real (E i r)) ≤ (q*b)*L := by
  rw [mul_assoc,mul_assoc q]
  constructor
  · refine (mul_le_mul_of_nonneg_left hs hp).trans ?_
    rw [← sum_sub_distrib,mul_sum]
    exact sum_le_sum fun i hi ↦ hl i (mem_range.mp hi)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hw hq)
    rw [mul_sum]
    exact sum_le_sum fun i hi ↦ hu i (mem_range.mp hi)

#print axioms Scheme.estimate
#print axioms first_from_budget
end
end KiwiLean.P5a.Crossing
