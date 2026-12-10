import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! Wave 10.3: finite independent-coordinate atom bound. The factorization
is a finite sum over coordinate assignments, not a measure-theory oracle. -/
namespace KiwiLean.Wave10_3Atoms
open Finset

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω] [DecidableEq ι]

theorem unique_fiber_atom_bound (s : Finset ι) (w : ι → Ω → ℝ)
    (wn : ∀ i x, 0 ≤ w i x) (wp : ∀ i, ∑ x, w i x = 1)
    (η : ℝ) (ηn : 0 ≤ η) (wa : ∀ i x, w i x ≤ η)
    (event : (ι → Ω) → Prop) [DecidablePred event]
    (unique : ∀ a b : ι → Ω, event a → event b → (∀ i, i ∉ s → a i=b i) → a=b) :
    (∑ x : ι → Ω, if event x then ∏ i, w i (x i) else 0) ≤ η^s.card := by
  classical
  let L := {i : ι // i ∈ s}
  let U := {i : ι // i ∉ s}
  let e : (ι → Ω) ≃ (L → Ω) × (U → Ω) :=
    Equiv.piEquivPiSubtypeProd (fun i => i∈s) (fun _ => Ω)
  let A (p : L → Ω) := ∏ i : L, w i.val (p i)
  let B (q : U → Ω) := ∏ i : U, w i.val (q i)
  have split (p : L → Ω) (q : U → Ω) :
      (∏ i : ι, w i (e.symm (p,q) i)) = A p * B q := by
    unfold A B
    calc
      _ = (∏ i ∈ (univ : Finset ι).filter (fun i => i ∈ s), w i (e.symm (p,q) i)) *
          (∏ i ∈ (univ : Finset ι).filter (fun i => i ∉ s), w i (e.symm (p,q) i)) :=
        (prod_filter_mul_prod_filter_not _ _ _).symm
      _ = _ := by
        rw [prod_subtype (p:=fun i => i ∈ s) _ (fun i => by simp),
            prod_subtype (p:=fun i => i ∉ s) _ (fun i => by simp)]
        congr 1 <;> apply prod_congr rfl <;> intro i _ <;>
          simp [e,Equiv.piEquivPiSubtypeProd,i.property]
  have ba (q : U → Ω) : 0 ≤ B q := prod_nonneg (fun _ _ => wn _ _)
  have card : Fintype.card L = s.card := by
    rw [Fintype.card_subtype]
    simp
  have aa (p : L → Ω) : A p ≤ η^s.card := by
    calc
      _ ≤ ∏ _ : L, η := prod_le_prod₀ (fun _ _ => wn _ _) (fun _ _ => wa _ _)
      _ = _ := by simp [card]
  have hB : ∑ q, B q = 1 := by
    unfold B
    rw [← Fintype.prod_sum]
    simp [wp]
  have bound (q : U → Ω) : (∑ p : L → Ω, if event (e.symm (p,q)) then A p else 0) ≤ η^s.card := by
    by_cases h : ∃ p : L → Ω, event (e.symm (p,q))
    · obtain ⟨p,hp⟩ := h
      rw [sum_eq_single p]
      · simpa [hp] using aa p
      · intro p' _ hne
        have hn : ¬event (e.symm (p',q)) := by
          intro h'
          have eq := unique _ _ h' hp (fun i hi => by simp [e,Equiv.piEquivPiSubtypeProd,hi])
          exact hne (congrArg Prod.fst (e.symm.injective eq))
        simp [hn]
      · simp
    · simp [not_exists.mp h,pow_nonneg ηn]
  have H := Equiv.sum_comp e.symm (fun x => if event x then ∏ i, w i (x i) else 0)
  rw [← H,Fintype.sum_prod_type]
  simp only [split]
  rw [sum_comm]
  calc
    _ = ∑ q, (∑ p : L → Ω, if event (e.symm (p,q)) then A p else 0)*B q := by
      apply sum_congr rfl
      intro q _
      rw [sum_mul]
      apply sum_congr rfl
      intro p _
      split <;> simp
    _ ≤ ∑ q, η^s.card * B q := sum_le_sum (fun q _ => mul_le_mul_of_nonneg_right (bound q) (ba q))
    _ = _ := by rw [← mul_sum,hB,mul_one]

#print axioms unique_fiber_atom_bound

section Linear
variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

/-- An independent pivot set makes every successful completion unique. -/
theorem linear_fiber_unique (s : Finset ι) (v : ι → W)
    (li : LinearIndependent F (fun i : s => v i.val)) (a b : ι → F)
    (ha : ∑ i, a i • v i=0) (hb : ∑ i, b i • v i=0)
    (hab : ∀ i, i ∉ s → a i=b i) : a=b := by
  classical
  have E : (∑ i, (a i-b i) • v i) = 0 := by
    simp [sub_smul,sum_sub_distrib,ha,hb]
  have E' : (∑ i : s, (a i.val-b i.val) • v i.val) = 0 := by
    rw [← sum_subtype s (fun _ => Iff.rfl) (fun i => (a i-b i) • v i)]
    have e : (∑ i ∈ s, (a i-b i) • v i) = ∑ i, (a i-b i) • v i := by
      rw [← sum_filter_add_sum_filter_not univ (fun i => i∈s)]
      simp only [filter_univ_mem] -- simplify the first filter
      have Z : (∑ i ∈ univ.filter (fun i => i∉s), (a i-b i) • v i) = 0 :=
        sum_eq_zero (fun i hi => by rw [hab i (mem_filter.mp hi).2,sub_self,zero_smul])
      rw [Z,add_zero]
    exact e.trans E
  funext i
  by_cases hi : i∈s
  · have h := (Fintype.linearIndependent_iff.mp li) (fun j => a j.val-b j.val) E' ⟨i,hi⟩
    exact sub_eq_zero.mp h
  · exact hab i hi

theorem linear_zero_upper_bound [Fintype F] (s : Finset ι) (v : ι → W)
    (li : LinearIndependent F (fun i : s => v i.val))
    (w : ι → F → ℝ) (wn : ∀ i x, 0 ≤ w i x) (wp : ∀ i, ∑ x, w i x = 1)
    (η : ℝ) (ηn : 0 ≤ η) (wa : ∀ i x, w i x ≤ η)
    [DecidableEq W] :
    (∑ x : ι → F, if (∑ i, x i • v i)=0 then ∏ i, w i (x i) else 0) ≤ η^s.card :=
  unique_fiber_atom_bound s w wn wp η ηn wa (fun x => (∑ i, x i • v i)=0)
    (fun a b ha hb hab => linear_fiber_unique s v li a b ha hb hab)

#print axioms linear_zero_upper_bound
end Linear
end KiwiLean.Wave10_3Atoms
