import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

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
