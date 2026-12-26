import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-! An independence-free void-probability criterion for the grid
representatives. The row laws, even the starting point in each row,
may change arbitrarily. No moment-determinacy theorem is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Finset Filter MeasureTheory
open scoped Topology

def alternatingBinom (m n : ℕ) : ℝ :=
  ∑ j ∈ range (m+1), (-1:ℝ)^j * (n.choose j : ℝ)

theorem alternating_zero (m : ℕ) : alternatingBinom m 0 = 1 := by
  unfold alternatingBinom
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj),Nat.cast_zero,mul_zero]
  · simp

theorem alternating_succ (m n : ℕ) :
    alternatingBinom m (n+1) = (-1:ℝ)^m * (n.choose m : ℝ) := by
  unfold alternatingBinom
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n:=n) (m:=m))

theorem alternating_void_bounds (k n : ℕ) :
    alternatingBinom (2*k+1) n ≤ (if n=0 then (1:ℝ) else 0) ∧
    (if n=0 then (1:ℝ) else 0) ≤ alternatingBinom (2*k) n := by
  cases n with
  | zero => simp [alternating_zero]
  | succ n =>
    have e : (-1:ℝ)^(2*k)=1 := by rw [pow_mul];norm_num
    have o : (-1:ℝ)^(2*k+1) = -1 := by rw [pow_succ,e,one_mul]
    simp only [Nat.succ_ne_zero,ite_false,alternating_succ,e,o,one_mul,neg_one_mul]
    exact ⟨neg_nonpos.mpr (Nat.cast_nonneg _),Nat.cast_nonneg _⟩

def binomMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → ℕ) (j : ℕ) : ℝ :=
  ∫ ω, ((N ω).choose j : ℝ) ∂μ

theorem genuine_bonferroni {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (N : Ω → ℕ) (meas : Measurable N)
    (int : ∀j,Integrable (fun ω => ((N ω).choose j : ℝ)) μ) (k : ℕ) :
    (∑j∈range (2*k+2),(-1:ℝ)^j * binomMoment μ N j) ≤ μ.real {ω | N ω = 0} ∧
    μ.real {ω | N ω = 0} ≤ ∑j∈range (2*k+1),(-1:ℝ)^j * binomMoment μ N j := by
  classical
  let A : Set Ω := {ω | N ω=0}
  have ma : MeasurableSet A := measurableSet_eq_fun meas measurable_const
  have mi : Integrable (A.indicator (fun _ : Ω => (1:ℝ))) μ := (integrable_const 1).indicator ma
  have mi' : ∫ ω, A.indicator (fun _ : Ω => (1:ℝ)) ω ∂μ = μ.real A := by
    simpa only [smul_eq_mul,mul_one] using (integral_indicator_const (μ:=μ) (1:ℝ) ma)
  have bd (ω : Ω) : alternatingBinom (2*k+1) (N ω) ≤ A.indicator (fun _ : Ω => (1:ℝ)) ω ∧
      A.indicator (fun _ : Ω => (1:ℝ)) ω ≤ alternatingBinom (2*k) (N ω) := by
    simpa only [Set.indicator_apply,A,Set.mem_ofPred_eq] using alternating_void_bounds k (N ω)
  have ia (j : ℕ) : Integrable (fun ω => alternatingBinom j (N ω)) μ :=
    integrable_finsetSum _ (fun i _ => (int i).const_mul ((-1:ℝ)^i))
  have ev (j : ℕ) : (∫ ω, alternatingBinom j (N ω) ∂μ) =
      ∑i∈range (j+1),(-1:ℝ)^i * binomMoment μ N i := by
    unfold alternatingBinom binomMoment
    rw [integral_finsetSum _ (fun i _ => (int i).const_mul ((-1:ℝ)^i))]
    simp only [integral_const_mul]
  have lo := integral_mono (ia _) mi (fun ω => (bd ω).1)
  have hi := integral_mono mi (ia _) (fun ω => (bd ω).2)
  rw [ev,mi'] at lo
  rw [ev,mi'] at hi
  exact ⟨lo,hi⟩

/-- Limits along an arbitrary filter; selecting an adverse starting point
separately at each radius is covered. -/
theorem poisson_void_of_binom_moments {ι : Type*} (F : Filter ι)
    (V : ι → ℝ) (M : ι → ℕ → ℝ) (intensity : ℝ)
    (mom : ∀ j, Tendsto (fun i => M i j) F (𝓝 (intensity^j / j.factorial)))
    (bounds : ∀ i k, (∑j∈range (2*k+2),(-1:ℝ)^j * M i j) ≤ V i ∧
       V i ≤ ∑j∈range (2*k+1),(-1:ℝ)^j * M i j) :
    Tendsto V F (𝓝 (Real.exp (-intensity))) := by
  let truncSum := fun n : ℕ => ∑j∈range n,(-1:ℝ)^j*(intensity^j / j.factorial)
  have e : Tendsto truncSum atTop (𝓝 (Real.exp (-intensity))) := by
    have H := (NormedSpace.expSeries_div_hasSum_exp (-intensity)).tendsto_sum_nat
    rw [←Real.exp_eq_exp_ℝ] at H
    simpa only [truncSum,neg_eq_neg_one_mul intensity,mul_pow,mul_div_assoc] using H
  have lo : Tendsto (fun k : ℕ => truncSum (2*k+2)) atTop (𝓝 (Real.exp (-intensity))) := by
    apply e.comp
    exact tendsto_atTop.2 (fun n => eventually_atTop.2 ⟨n,fun k h => by omega⟩)
  have hi : Tendsto (fun k : ℕ => truncSum (2*k+1)) atTop (𝓝 (Real.exp (-intensity))) := by
    apply e.comp
    exact tendsto_atTop.2 (fun n => eventually_atTop.2 ⟨n,fun k h => by omega⟩)
  have poly (m : ℕ) : Tendsto (fun i => ∑j∈range m,(-1:ℝ)^j*M i j) F (𝓝 (truncSum m)) :=
    tendsto_finsetSum _ (fun j _ => (mom j).const_mul _)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨k,hk⟩ := (lo.eventually_const_lt ha).exists
    filter_upwards [(poly (2*k+2)).eventually_const_lt hk] with i h
    exact h.trans_le (bounds i k).1
  · intro a ha
    obtain ⟨k,hk⟩ := (hi.eventually_lt_const ha).exists
    filter_upwards [(poly (2*k+1)).eventually_lt_const hk] with i h
    exact (bounds i k).2.trans_lt h

#print axioms genuine_bonferroni
#print axioms poisson_void_of_binom_moments
end KiwiLean.S0003


/-! Independent work-lean finite-intersection Bonferroni identity. -/

/-! A finite Bonferroni bound with the last retained factorial
moment as remainder. No independence is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology

lemma alternating_choose (n m : ℕ) :
    (∑ k ∈ Finset.range (m+1), (-1:ℝ)^k * (n+1).choose k) = (-1:ℝ)^m * n.choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
    ring

lemma alternating_error (n m : ℕ) :
    |(if n = 0 then (1:ℝ) else 0) -
      ∑ k ∈ Finset.range (m+1), (-1:ℝ)^k * n.choose k| ≤ n.choose m := by
  cases n with
  | zero =>
    have H : (∑ k ∈ Finset.range (m+1), (-1:ℝ)^k * Nat.choose 0 k) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ h
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero h),Nat.cast_zero,mul_zero]
      simp
    rw [H,ite_eq_left rfl,sub_self,abs_zero]
    positivity
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero _),alternating_choose,zero_sub,abs_neg,abs_mul,abs_pow,
      abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by positivity)]
    exact Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.le_succ n))

variable {α Ω : Type*}

def joint (A : α → Set Ω) (t : Finset α) := ⋂ i ∈ t, A i

def noneHit (A : α → Set Ω) (s : Finset α) := {ω | ∀ i ∈ s, ω ∉ A i}

def hits (A : α → Set Ω) (s : Finset α) (ω : Ω) : Finset α := by
  classical
  exact s.filter fun i => ω ∈ A i

lemma hits_mem {A : α → Set Ω} {s : Finset α} {ω : Ω} {i : α} :
    i ∈ hits A s ω ↔ i ∈ s ∧ ω ∈ A i := by
  classical
  simp [hits]

lemma none_eq (A : α → Set Ω) (s : Finset α) (ω : Ω) :
    (noneHit A s).indicator (fun _ => (1:ℝ)) ω =
      if (hits A s ω).card = 0 then 1 else 0 := by
  classical
  have E : ω ∈ noneHit A s ↔ (hits A s ω).card = 0 := by
    simp only [noneHit,mem_ofPred_eq,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem,
      hits_mem,not_and]
  simp only [indicator,E]

def multiplicity (A : α → Set Ω) (s : Finset α) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ s.powersetCard k, (joint A t).indicator (fun _ => (1:ℝ)) ω

lemma multiplicity_eq (A : α → Set Ω) (s : Finset α) (k : ℕ) (ω : Ω) :
    multiplicity A s k ω = (hits A s ω).card.choose k := by
  classical
  have H (t : Finset α) : t ∈ (hits A s ω).powersetCard k ↔
      t ∈ s.powersetCard k ∧ ω ∈ joint A t := by
    simp only [Finset.mem_powersetCard,Finset.subset_iff,hits_mem,joint,mem_iInter]
    exact ⟨fun h => ⟨⟨fun i e => (h.1 e).1,h.2⟩,fun i e => (h.1 e).2⟩,
      fun h => ⟨fun i e => ⟨h.1.1 e,h.2 i e⟩,h.1.2⟩⟩
  have E : (s.powersetCard k).filter (fun t => ω ∈ joint A t) = (hits A s ω).powersetCard k :=
    Finset.ext fun t => by rw [H,Finset.mem_filter]
  simp only [multiplicity,Set.indicator,←Finset.sum_filter,E,Finset.sum_const,
    Finset.card_powersetCard,nsmul_eq_mul,mul_one]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def moment (P : Measure Ω) (A : α → Set Ω) (s : Finset α) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard k, P.real (joint A t)

lemma joint_meas {A : α → Set Ω} (h : ∀ i, MeasurableSet (A i)) (t : Finset α) :
    MeasurableSet (joint A t) := t.measurableSet_biInter fun i _ => h i

lemma none_meas {A : α → Set Ω} (h : ∀ i, MeasurableSet (A i)) (s : Finset α) :
    MeasurableSet (noneHit A s) := by
  simp only [noneHit,ofPred_forall]
  exact s.measurableSet_biInter fun i _ => (h i).compl

theorem bonferroni {A : α → Set Ω} (h : ∀ i, MeasurableSet (A i))
    (s : Finset α) (m : ℕ) :
    |P.real (noneHit A s) - ∑ k ∈ Finset.range (m+1), (-1:ℝ)^k * moment P A s k| ≤
      moment P A s m := by
  let X := (noneHit A s).indicator (fun _ => (1:ℝ))
  let Y := multiplicity A s
  have T (t : Finset α) : Integrable ((joint A t).indicator (fun _ => (1:ℝ))) P :=
    (integrable_const _).indicator (joint_meas h t)
  have I (k : ℕ) : Integrable (Y k) P :=
    integrable_finsetSum _ fun t _ => T t
  have E (k : ℕ) : (∫ ω, Y k ω ∂P) = moment P A s k := by
    unfold Y multiplicity moment
    rw [integral_finsetSum _ (fun t _ => T t)]
    apply Finset.sum_congr rfl
    intro t _
    rw [integral_indicator_const _ (joint_meas h t),smul_eq_mul,mul_one]
  have IX : Integrable X P := (integrable_const _).indicator (none_meas h s)
  have B (k : ℕ) : Integrable (fun ω => (-1:ℝ)^k * Y k ω) P := (I k).const_mul _
  have K : |∫ ω, X ω - ∑ k ∈ Finset.range (m+1), (-1:ℝ)^k * Y k ω ∂P| ≤ ∫ ω, Y m ω ∂P := by
    apply (abs_integral_le_integral_abs).trans
    apply integral_mono (IX.sub (integrable_finsetSum _ (fun k _ => B k))).abs (I m)
    intro ω
    simp only [Pi.sub_apply,X,Y,none_eq,multiplicity_eq]
    exact alternating_error _ _
  rw [integral_sub IX (integrable_finsetSum _ (fun k _ => B k)),integral_finsetSum _ (fun k _ => B k),
    show (∫ ω, X ω ∂P) = P.real (noneHit A s) from by
      unfold X; rw [integral_indicator_const _ (none_meas h s),smul_eq_mul,mul_one]] at K
  simpa only [integral_const_mul,E] using K

end KiwiLean.S0003

#print axioms KiwiLean.S0003.bonferroni
