import KiwiLean.R033.PfaffianPairs

/-! The alternating baseline matrix. Its minor expansion cancels
the shuffle signs in the Pfaffian of a sum. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset
variable {ι : Type*} [LinearOrder ι]

theorem spinParity_sum (S : Finset ι) :
    (∑ i ∈ S, spinParity S i) = if Even S.card then 0 else 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let k := S.min' h
      have km : k ∈ S := min'_mem S _
      let T := S.erase k
      have kn : k ∉ T := notMem_erase _ _
      have kt : ∀ j ∈ T, k < j := fun j hj =>
        (S.min'_le j (mem_of_mem_erase hj)).lt_of_ne (mem_erase.mp hj).1.symm
      have s : insert k T = S := insert_erase km
      have eq : (∑ i ∈ T, spinParity (insert k T) i) = -(∑ i ∈ T, spinParity T i) := by
        rw [←sum_neg_distrib]
        refine sum_congr rfl fun i hi => ?_
        rw [spinParity_insert kn,show pfSign k i = -1 from ite_eq_left (kt i hi),neg_one_mul]
      rw [←s,sum_insert kn,eq,spinParity_insert kn,spinParity_first kt,
        show pfSign k k = 1 by simp [pfSign],ih T (erase_ssubset km),
        card_insert_of_notMem kn]
      by_cases e : Even T.card <;> simp [e,Nat.even_add_one]
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem pfCross_left_two {T : Finset ι} {i j : ι} (V : Finset ι)
    (it : i ∉ T) (jt : j ∉ T) (ij : i ≠ j) :
    pfCross (insert i (insert j T)) V =
      spinParity V i * (spinParity V j * pfCross T V) := by
  rw [pfCross_left V (show i ∉ insert j T by simp [it,ij]),pfCross_left V jt]

theorem pfCross_right_two {T V : Finset ι} {i j : ι}
    (it : i ∉ T) (jt : j ∉ T) (iv : i ∉ V) (jv : j ∉ V) (ij : i ≠ j) :
    pfCross T (insert i (insert j V)) =
      spinParity T i * (spinParity T j * pfCross T V) := by
  change _ = (∏ a ∈ T, pfSign a i) * ((∏ a ∈ T, pfSign a j) * _)
  unfold pfCross
  rw [←prod_mul_distrib,←prod_mul_distrib]
  refine prod_congr rfl fun a ha => ?_
  rw [spinParity_insert (show i ∉ insert j V by simp [iv,ij]),spinParity_insert jv,
    pfSign_swap (ne_of_mem_of_not_mem ha it),pfSign_swap (ne_of_mem_of_not_mem ha jt)]
  ring

def pfOrder (i j : ι) : ℝ := if i < j then 1 else if j < i then -1 else 0

theorem pfOrder_skew (i j : ι) : pfOrder i j = -pfOrder j i := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [pfOrder,h,h.not_gt]
  · simp [pfOrder]
  · simp [pfOrder,h,h.not_gt]

variable [Fintype ι]
def pfBaseline (S : Finset ι) : ℝ :=
  if Even S.card then pfCross S (univ \ S) else 0

def pfAlternating : Matrix ι ι ℝ :=
  .of fun i j => -(spinParity univ i * spinParity univ j) * pfOrder i j

theorem spinParity_split (S : Finset ι) (i : ι) :
    spinParity univ i = spinParity S i * spinParity (univ \ S) i := by
  unfold spinParity
  rw [←prod_union disjoint_sdiff_self_right,union_sdiff_of_subset (subset_univ _)]

theorem pfBaseline_insert {T : Finset ι} {i j : ι}
    (it : i ∉ T) (jt : j ∉ T) (ij : i ≠ j) :
    pfBaseline (insert i (insert j T)) =
      -(spinParity univ i * spinParity univ j) * pfBaseline T := by
  let S := insert i (insert j T)
  let V := univ \ S
  have iv : i ∉ V := by simp [V,S]
  have jv : j ∉ V := by simp [V,S]
  have e : univ \ T = insert i (insert j V) := by ext a; simp [V,S]; grind
  have s : i ∉ insert j T := by simp [it,ij]
  have di : spinParity univ i = pfSign j i * spinParity T i * spinParity V i := by
    rw [spinParity_split S]
    unfold S
    rw [spinParity_insert s,spinParity_insert jt,show pfSign i i = 1 by simp [pfSign],one_mul]
  have dj : spinParity univ j = pfSign i j * spinParity T j * spinParity V j := by
    rw [spinParity_split S]
    unfold S
    rw [spinParity_insert s,spinParity_insert jt,show pfSign j j = 1 by simp [pfSign],one_mul]
  unfold pfBaseline
  simp only [card_insert_of_notMem s,card_insert_of_notMem jt,Nat.even_add_one,not_not]
  split
  · rw [e,pfCross_right_two it jt iv jv ij,pfCross_left_two _ it jt ij,
      di,dj,pfSign_swap ij]
    have m : pfSign j i * pfSign j i * (spinParity T i * spinParity T i) *
        (spinParity T j * spinParity T j) = 1 := by simp
    change spinParity V i * (spinParity V j * pfCross T V) = _
    linear_combination -spinParity V i * spinParity V j * pfCross T V * m
  · simp

theorem pfBaseline_witness : PfaffianWitness (pfAlternating : Matrix ι ι ℝ) pfBaseline where
  skew := fun i j => by
    simp only [pfAlternating,Matrix.of_apply]
    rw [pfOrder_skew i j]
    ring
  empty := by simp [pfBaseline,pfCross]
  first := by
    intro k S h
    have kn : k ∉ S := fun a => (h k a).false
    have e (j) (jm : j ∈ S) :
        pfAlternating k j * (spinParity S j * pfBaseline (S.erase j)) =
          spinParity S j * pfBaseline (insert k S) := by
      have m := pfBaseline_insert (T := S.erase j)
        (fun a => kn (mem_of_mem_erase a)) (notMem_erase _ _) (h j jm).ne
      rw [insert_erase jm] at m
      rw [m,pfAlternating,Matrix.of_apply,show pfOrder k j = 1 by simp [pfOrder,h j jm]]
      ring
    rw [pfContract,sum_congr rfl e,←Finset.sum_mul,spinParity_sum]
    by_cases ev : Even S.card
    · simp [ev,pfBaseline,card_insert_of_notMem kn,Nat.even_add_one]
    · simp [ev]

#print axioms pfBaseline_witness
end KiwiLean.R033
