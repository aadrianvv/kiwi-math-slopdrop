import KiwiLean.R033.SpinProducts

/-! A first-row Pfaffian recursion determines the corresponding
expansion along every row, including the zero from a repeated row.
We use this directly for determinants, without a choice of matchings. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset

variable {ι : Type*} [LinearOrder ι]
def pfSign (i j : ι) : ℝ := if i < j then -1 else 1

@[simp] theorem pfSign_sq (i j : ι) : pfSign i j * pfSign i j = 1 := by
  unfold pfSign
  split <;> norm_num

theorem pfSign_swap {i j : ι} (h : i ≠ j) : pfSign i j = -pfSign j i := by
  rcases h.lt_or_gt with h|h
  · simp [pfSign,h,h.not_gt]
  · simp [pfSign,h,h.not_gt]

@[simp] theorem spinParity_sq (S : Finset ι) (i : ι) :
    spinParity S i * spinParity S i = 1 := by
  change (∏ j ∈ S, pfSign j i) * (∏ j ∈ S, pfSign j i) = 1
  rw [←prod_mul_distrib]
  simp

theorem spinParity_ne (S : Finset ι) (i : ι) : spinParity S i ≠ 0 :=
  left_ne_zero_of_mul_eq_one (spinParity_sq S i)

theorem spinParity_insert {S : Finset ι} {i : ι} (h : i ∉ S) (j : ι) :
    spinParity (insert i S) j = pfSign i j * spinParity S j :=
  prod_insert h

theorem spinParity_erase_left {S : Finset ι} {i : ι} (h : i ∈ S) (j : ι) :
    spinParity S j = pfSign i j * spinParity (S.erase i) j :=
  (mul_prod_erase _ _ h).symm

theorem spinParity_swap {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
    spinParity S i * spinParity (S.erase i) j =
      -(spinParity S j * spinParity (S.erase j) i) := by
  rw [spinParity_erase_left hj i,spinParity_erase_left hi j,pfSign_swap ne]
  ring

theorem spinParity_first {S : Finset ι} {i : ι} (hi : ∀ j ∈ S, i < j) :
    spinParity S i = 1 :=
  prod_eq_one fun j hj => by simp [(hi j hj).not_gt]

def pfContract (u : ι → ℝ) (p : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ j ∈ S, u j * (spinParity S j * p (S.erase j))

theorem sum_erase_flip (S : Finset ι) (f : ι → ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, f i j) = ∑ j ∈ S, ∑ i ∈ S.erase j, f i j := by
  have e (i : ι) (g : ι → ℝ) :
      (∑ j ∈ S.erase i, g j) = ∑ j ∈ S, if j ≠ i then g j else 0 := by
    rw [←sum_filter]
    congr 1
    ext j
    simp [and_comm]
  simp_rw [e]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by simp [ne_comm]

theorem pfContract_swap (u v : ι → ℝ) (p : Finset ι → ℝ) (S : Finset ι) :
    pfContract u (pfContract v p) S = -pfContract v (pfContract u p) S := by
  simp only [pfContract,Finset.mul_sum]
  rw [sum_erase_flip S (fun i j => u i * (spinParity S i *
    (v j * (spinParity (S.erase i) j * p ((S.erase i).erase j))))),←sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [←sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨nij,im⟩ := mem_erase.mp hi
  rw [erase_right_comm]
  linear_combination u i * v j * p ((S.erase j).erase i) * spinParity_swap im hj nij

/-- All principal Pfaffians of a skew matrix, described by a first-row recursion. -/
structure PfaffianWitness (C : Matrix ι ι ℝ) (p : Finset ι → ℝ) : Prop where
  skew : ∀ i j, C i j = -C j i
  empty : p ∅ = 1
  first : ∀ {i : ι} {S : Finset ι}, (∀ j ∈ S, i < j) → p (insert i S) = pfContract (C i) p S

namespace PfaffianWitness
variable {C : Matrix ι ι ℝ} {p : Finset ι → ℝ} (w : PfaffianWitness C p)
include w

theorem diag (i : ι) : C i i = 0 := by linarith [w.skew i i]

theorem first_insert {k : ι} {T : Finset ι} (hk : ∀ j ∈ T, k < j)
    (i : ι) :
    pfContract (C i) p (insert k T) = C i k * p T - pfContract (C i) (pfContract (C k) p) T := by
  have kn : k ∉ T := fun a => (hk k a).false
  unfold pfContract
  rw [sum_insert kn,spinParity_insert kn,spinParity_first hk,erase_insert kn,
    show pfSign k k = 1 by simp [pfSign],one_mul,one_mul,sub_eq_add_neg,←sum_neg_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
  rw [spinParity_insert kn,show pfSign k j = -1 from ite_eq_left (hk j hj),
    erase_insert_of_ne (hk j hj).ne,w.first (fun a ha => hk a (mem_of_mem_erase ha))]
  unfold pfContract
  ring

theorem row (i : ι) (S : Finset ι) (hi : i ∉ S) :
    spinParity S i * p (insert i S) = pfContract (C i) p S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ j ∈ S, i < j
    · rw [spinParity_first h,one_mul,w.first h]
    push Not at h
    obtain ⟨a,ha,na⟩ := h
    let k := S.min' ⟨a,ha⟩
    have km : k ∈ S := min'_mem S _
    have ki : k < i := lt_of_le_of_ne ((S.min'_le a ha).trans na)
      (by rintro rfl; exact hi km)
    let T := S.erase k
    have kn : k ∉ T := notMem_erase _ _
    have kt : ∀ j ∈ T, k < j := fun j hj =>
      (S.min'_le j (mem_of_mem_erase hj)).lt_of_ne (mem_erase.mp hj).1.symm
    have ti : i ∉ T := fun h => hi (mem_of_mem_erase h)
    have hki : ∀ j ∈ insert i T, k < j := by
      intro j hj
      rcases mem_insert.mp hj with rfl|jm
      · exact ki
      · exact kt _ jm
    have s : insert k T = S := insert_erase km
    rw [←s,spinParity_insert kn,show pfSign k i = -1 from ite_eq_left ki,
      insert_comm,w.first hki,w.first_insert kt,pfContract_swap,sub_neg_eq_add]
    conv_lhs => rhs; unfold pfContract; rw [sum_insert ti,erase_insert ti,
      spinParity_insert ti,show pfSign i i = 1 by simp [pfSign],one_mul]
    rw [mul_add,w.skew k i]
    congr 1
    · linear_combination C i k * p T * spinParity_sq T i
    unfold pfContract
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have ji : j ≠ i := ne_of_mem_of_not_mem hj ti
    have sub : T.erase j ⊂ S :=
      (erase_subset _ _).trans_ssubset (erase_ssubset km)
    have d := ih _ sub (fun hm => hi (sub.1 hm))
    rw [spinParity_insert ti,erase_insert_of_ne ji.symm,←show
      spinParity (T.erase j) i * p (insert i (T.erase j)) =
        ∑ a ∈ T.erase j, C i a * (spinParity (T.erase j) a * p ((T.erase j).erase a)) from d,
      spinParity_erase_left hj i,pfSign_swap ji]
    linear_combination C k j * spinParity T j * spinParity (T.erase j) i *
      p (insert i (T.erase j)) * pfSign_sq i j

theorem repeated (i : ι) (S : Finset ι) (hi : i ∈ S) :
    pfContract (C i) p S = 0 := by
  let T := S.erase i
  have hh : pfContract (C i) (pfContract (C i) p) T = 0 := by
    linarith [pfContract_swap (C i) (C i) p T]
  suffices pfContract (C i) p S = -spinParity T i * pfContract (C i) (pfContract (C i) p) T by
    rw [this,hh,mul_zero]
  unfold pfContract
  rw [←add_sum_erase _ _ hi,w.diag,zero_mul,zero_add,Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨ji,jm⟩ := mem_erase.mp hj
  have nin : i ∉ (S.erase j).erase i := notMem_erase _ _
  have e := w.row i _ nin
  rw [insert_erase (mem_erase.mpr ⟨ji.symm,hi⟩),erase_right_comm] at e
  change _ = -spinParity T i * (C i j * (spinParity T j * pfContract (C i) p (T.erase j)))
  dsimp only [T]
  rw [←e]
  have z := spinParity_swap hi jm ji.symm
  have h : spinParity S j = -(spinParity (S.erase i) i * spinParity (S.erase i) j *
      spinParity ((S.erase i).erase j) i) := by
    rw [spinParity_erase,erase_right_comm,spinParity_erase]
    linear_combination spinParity (S.erase j) i * z -
      spinParity S j * spinParity_sq (S.erase j) i
  rw [h]
  ring

end PfaffianWitness
#print axioms PfaffianWitness.repeated
end KiwiLean.R033
