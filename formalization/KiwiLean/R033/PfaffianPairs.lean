import KiwiLean.R033.PfaffianWitness

/-! Sums over two complementary subsets, with the shuffle sign. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset
variable {ι : Type*} [LinearOrder ι]
def pfPairs (f : Finset ι → Finset ι → ℝ) (S : Finset ι) :=
  ∑ U ∈ S.powerset, f U (S \ U)

theorem pfPairs_congr {f g : Finset ι → Finset ι → ℝ} {S : Finset ι}
    (h : ∀ U V, U ∪ V = S → Disjoint U V → f U V = g U V) :
    pfPairs f S = pfPairs g S := by
  refine sum_congr rfl fun U hu => ?_
  exact h _ _ (union_sdiff_of_subset (mem_powerset.mp hu)) disjoint_sdiff_self_right

theorem pfPairs_swap (f : Finset ι → Finset ι → ℝ) (S : Finset ι) :
    pfPairs f S = pfPairs (fun U V => f V U) S := by
  refine sum_bij' (fun U _ => S \ U) (fun U _ => S \ U)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
  intro U hu
  simp only [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hu)]

theorem pfPairs_insert (f : Finset ι → Finset ι → ℝ) {S : Finset ι} {k : ι} (kn : k ∉ S) :
    pfPairs f (insert k S) =
      pfPairs (fun U V => f (insert k U) V) S + pfPairs (fun U V => f U (insert k V)) S := by
  unfold pfPairs
  rw [sum_powerset_insert kn,add_comm]
  congr 1
  · refine sum_congr rfl fun U hu => ?_
    have e : insert k S \ insert k U = S \ U := by ext i; simp; grind
    rw [e]
  · refine sum_congr rfl fun U hu => ?_
    have n : k ∉ U := fun h => kn (mem_powerset.mp hu h)
    have e : insert k S \ U = insert k (S \ U) := by ext i; simp; grind
    rw [e]

theorem pfPairs_sum_left (F : ι → Finset ι → Finset ι → ℝ) (S : Finset ι) :
    pfPairs (fun U V => ∑ j ∈ U, F j (U.erase j) V) S =
      ∑ j ∈ S, pfPairs (F j) (S.erase j) := by
  have e : pfPairs (fun U V => ∑ j ∈ U, F j (U.erase j) V) S =
      pfPairs (fun U V => ∑ j ∈ S, if j ∈ U then F j (U.erase j) V else 0) S := by
    refine pfPairs_congr fun U V he _ => ?_
    rw [←sum_filter,←he,show (U ∪ V).filter (· ∈ U) = U by ext i; simp]
  rw [e]
  unfold pfPairs
  rw [sum_comm]
  refine sum_congr rfl fun j jm => ?_
  let f := fun (U V : Finset ι) => if j ∈ U then F j (U.erase j) V else 0
  change pfPairs f S = pfPairs (F j) (S.erase j)
  have he := pfPairs_insert f (notMem_erase j S)
  rw [insert_erase jm] at he
  rw [he]
  have ez : pfPairs (fun U V => f U (insert j V)) (S.erase j) = 0 := by
    refine sum_eq_zero fun U hu => ?_
    have n : j ∉ U := fun h => notMem_erase _ _ (mem_powerset.mp hu h)
    simp [f,n]
  rw [ez,add_zero]
  refine pfPairs_congr fun U V he _ => ?_
  have n : j ∉ U := by
    intro m
    have hu : j ∈ U ∪ V := mem_union_left _ m
    rw [he] at hu
    exact notMem_erase _ _ hu
  simp [f,erase_insert n]

theorem pfPairs_sum_right (F : ι → Finset ι → Finset ι → ℝ) (S : Finset ι) :
    pfPairs (fun U V => ∑ j ∈ V, F j U (V.erase j)) S =
      ∑ j ∈ S, pfPairs (F j) (S.erase j) := by
  rw [pfPairs_swap,pfPairs_sum_left (fun j U V => F j V U)]
  exact sum_congr rfl fun j _ => (pfPairs_swap _ _).symm

def pfCross (U V : Finset ι) : ℝ := ∏ i ∈ U, spinParity V i

@[simp] theorem pfCross_sq (U V : Finset ι) : pfCross U V * pfCross U V = 1 := by
  simp [pfCross,←prod_mul_distrib]

theorem pfCross_left {U : Finset ι} (V : Finset ι) {k : ι} (hk : k ∉ U) :
    pfCross (insert k U) V = spinParity V k * pfCross U V := prod_insert hk

theorem pfCross_erase_left {U : Finset ι} (V : Finset ι) {j : ι} (hj : j ∈ U) :
    pfCross U V = spinParity V j * pfCross (U.erase j) V :=
  (mul_prod_erase _ _ hj).symm

theorem pfCross_erase_right {V : Finset ι} (U : Finset ι) {k j : ι}
    (hk : ∀ a ∈ U, k < a) (kv : k ∉ V) (hj : j ∈ V) (ju : j ∉ U) :
    pfCross U (insert k V) = spinParity U j * pfCross U (V.erase j) := by
  unfold pfCross
  change _ = (∏ i ∈ U, pfSign i j) * _
  rw [←prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [spinParity_insert kv,spinParity_erase_left hj,pfSign_swap (ne_of_mem_of_not_mem hi ju),
    show pfSign k i = -1 from ite_eq_left (hk i hi)]
  ring

end KiwiLean.R033
