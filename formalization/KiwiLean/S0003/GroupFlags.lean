import KiwiLean.S0003.FlagMeasure

/-! Inclusion-exclusion for fixed finite tests made at several
anchors. No assumptions on overlaps or dependence are needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

lemma flag_and (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
  classical
  by_cases h : p <;> simp [flag,h]

lemma flag_all {ι : Type*} [Fintype ι] (P : ι → Prop) :
    flag (∀ i, P i) = ∏ i, flag (P i) := by
  by_cases h : ∀ i, P i
  · rw [flag_true h]
    simp [fun i => flag_true (h i)]
  rw [flag_false h]
  push Not at h
  obtain ⟨i,h⟩ := h
  exact (Finset.prod_eq_zero (Finset.mem_univ i) (flag_false h)).symm

lemma exclude_flag {α : Type*} (Z : Finset α) (P : α → Prop) :
    flag (∀ x ∈ Z, ¬ P x) =
      ∑ Y ∈ Z.powerset, (-1:ℝ)^Y.card * flag (∀ x ∈ Y, P x) := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp [flag_true]
  | @insert x Z e ih =>
    rw [Finset.sum_powerset_insert e,←ih,Finset.forall_mem_insert]
    by_cases h : P x
    · have J : (∑ Y ∈ Z.powerset, (-1:ℝ)^(insert x Y : Finset α).card *
          flag (∀ z ∈ insert x Y, P z)) = -flag (∀ z ∈ Z, ¬P z) := by
        rw [ih,←Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro Y hY
        rw [Finset.card_insert_of_notMem (fun k => e (Finset.mem_powerset.mp hY k)),
          Finset.forall_mem_insert,and_iff_right h,pow_succ]
        ring
      rw [J,add_neg_cancel,flag_false (fun k => k.1 h)]
    simp [h,flag_false]

variable {ι α Ω : Type*} [Fintype ι]

def tests (Z : Finset α) : Finset (ι → Finset α) := by
  classical
  exact Fintype.piFinset (fun _ : ι => Z.powerset)

def coeff (Y : ι → Finset α) := ∏ i, (-1:ℝ)^(Y i).card

lemma coeff_abs (Y : ι → Finset α) : |coeff Y| = 1 := by
  simp [coeff,Finset.abs_prod,abs_pow]

variable (A : ι → Set Ω) (B : ι → α → Set Ω)

def missGroup (Z : Finset α) : Set Ω := {w | ∀ i, w ∈ A i ∧ ∀ x ∈ Z, w ∉ B i x}

def hitGroup (Y : ι → Finset α) : Set Ω := {w | ∀ i, w ∈ A i ∧ ∀ x ∈ Y i, w ∈ B i x}

lemma group_identity (Z : Finset α) (w : Ω) :
    flag (w ∈ missGroup A B Z) =
      ∑ Y ∈ tests Z, coeff Y * flag (w ∈ hitGroup A B Y) := by
  classical
  have K (i : ι) : flag (w ∈ A i ∧ ∀ x ∈ Z, w ∉ B i x) =
      ∑ Y ∈ Z.powerset, (-1:ℝ)^Y.card * flag (w ∈ A i ∧ ∀ x ∈ Y, w ∈ B i x) := by
    rw [flag_and,exclude_flag Z (fun x => w ∈ B i x),Finset.mul_sum]
    exact Finset.sum_congr rfl fun Y _ => by rw [flag_and];ring
  simp only [missGroup,hitGroup,mem_ofPred_eq,flag_all,K]
  rw [Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun Y _ => Finset.prod_mul_distrib

end Arrangement
end KiwiLean.S0003
