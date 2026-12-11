module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerOrderSwap
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators
variable {n : ℕ} {R K : Type*} [AddCommGroup K]

def zeroSumAddSubgroup (n : ℕ) (K : Type*) [AddCommGroup K] : AddSubgroup (Fin (n+1) → K) where
  carrier := {x | ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ∑ i, x i = 0 at hx
    change ∑ i, y i = 0 at hy
    change ∑ i, (x i + y i) = 0
    rw [Finset.sum_add_distrib,hx,hy,add_zero]
  neg_mem' := by
    intro x hx
    change ∑ i, x i = 0 at hx
    change ∑ i, -x i = 0
    rw [Finset.sum_neg_distrib,hx,neg_zero]

abbrev ZeroSumVec (n : ℕ) (K : Type*) [AddCommGroup K] := zeroSumAddSubgroup n K

def cutIndices (n k : ℕ) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun i : Fin (n+1) => i.val < k)

theorem cutIndices_insert (k : Fin (n+1)) :
    cutIndices n (k.val+1) = insert k (cutIndices n k.val) := by
  ext i
  simp only [cutIndices,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
  have h : i=k ↔ i.val=k.val := ⟨fun h => h ▸ rfl,Fin.ext⟩
  rw [h]
  omega

def cutSum (s : FinOrder (n+1)) (v : Fin (n+1) → K) (k : ℕ) : K :=
  ∑ i ∈ cutIndices n k, v (s i)

theorem cutSum_succ (s : FinOrder (n+1)) (v : Fin (n+1) → K) (k : Fin (n+1)) :
    cutSum s v (k.val+1) = v (s k)+cutSum s v k.val := by
  unfold cutSum
  rw [cutIndices_insert,Finset.sum_insert (by simp [cutIndices])]

@[simp] theorem cutSum_zero (s : FinOrder (n+1)) (v : Fin (n+1) → K) :
    cutSum s v 0 = 0 := by simp [cutSum,cutIndices]

theorem cutSum_full (s : FinOrder (n+1)) (v : Fin (n+1) → K) :
    cutSum s v (n+1) = ∑ i, v i := by
  unfold cutSum cutIndices
  have H (i : Fin (n+1)) : i.val < n+1 := i.isLt
  simp only [Finset.filter_true_of_mem (fun i _ => H i)]
  exact Equiv.sum_comp s v

def prefixCoord (s : FinOrder (n+1)) (v : ZeroSumVec n K) (i : Fin n) : K :=
  -cutSum s v.val (i.val+1)

def paddedCoord (y : Fin n → K) (k : ℕ) : K :=
  if h : 0<k ∧ k≤n then y ⟨k-1,by omega⟩ else 0

def fromPrefixRaw (s : FinOrder (n+1)) (y : Fin n → K) (x : Fin (n+1)) : K :=
  paddedCoord y (s.symm x).val - paddedCoord y ((s.symm x).val+1)

theorem cutSum_fromPrefix (s : FinOrder (n+1)) (y : Fin n → K) (k : ℕ) (hk : k≤n+1) :
    cutSum s (fromPrefixRaw s y) k = -paddedCoord y k := by
  induction k with
  | zero => simp [paddedCoord]
  | succ k ih =>
    let j : Fin (n+1) := ⟨k,by omega⟩
    change cutSum s (fromPrefixRaw s y) (j.val+1) = _
    rw [cutSum_succ,ih (by omega)]
    simp only [fromPrefixRaw,Equiv.symm_apply_apply]
    change paddedCoord y k - paddedCoord y (k+1) + -paddedCoord y k = _
    abel

def fromPrefix (s : FinOrder (n+1)) (y : Fin n → K) : ZeroSumVec n K :=
  ⟨fromPrefixRaw s y, by
    change ∑ i, fromPrefixRaw s y i = 0
    rw [← cutSum_full s,cutSum_fromPrefix s y _ le_rfl]
    simp [paddedCoord]⟩

theorem padded_prefixCoord (s : FinOrder (n+1)) (v : ZeroSumVec n K) {k : ℕ} (hk : k≤n+1) :
    paddedCoord (prefixCoord s v) k = -cutSum s v.val k := by
  by_cases h : 0<k ∧ k≤n
  · rw [paddedCoord,dite_eq_left h,prefixCoord]
    congr 2
    exact Nat.sub_add_cancel h.1
  · rw [paddedCoord,dite_eq_right h]
    by_cases h0 : k=0
    · simp [h0]
    · have hlast : k=n+1 := by omega
      rw [hlast,cutSum_full]
      have hsum : ∑ i, v.val i = 0 := v.property
      rw [hsum,neg_zero]

def prefixChart (s : FinOrder (n+1)) : ZeroSumVec n K ≃+ (Fin n → K) where
  toFun := prefixCoord s
  invFun := fromPrefix s
  left_inv v := by
    apply Subtype.ext
    funext x
    change fromPrefixRaw s (prefixCoord s v) x = v.val x
    let j := s.symm x
    rw [fromPrefixRaw,padded_prefixCoord s v j.isLt.le,
      padded_prefixCoord s v (show j.val+1≤n+1 by have := j.isLt; omega)]
    change -cutSum s v.val j.val - -cutSum s v.val (j.val+1) = _
    rw [cutSum_succ,show s j=x from s.apply_symm_apply x]
    abel
  right_inv y := by
    funext i
    unfold prefixCoord
    change -cutSum s (fromPrefixRaw s y) (i.val+1) = y i
    have h : 0 < i.val+1 ∧ i.val+1 ≤ n := ⟨by omega,i.isLt⟩
    rw [cutSum_fromPrefix s y _ (by omega),neg_neg,paddedCoord,dite_eq_left h]
    congr
  map_add' v w := by
    funext i
    change -(∑ j ∈ cutIndices n (i.val+1), (v.val (s j)+w.val (s j))) =
      -(∑ j ∈ cutIndices n (i.val+1),v.val (s j)) +
      -(∑ j ∈ cutIndices n (i.val+1),w.val (s j))
    rw [Finset.sum_add_distrib,neg_add]

#print axioms prefixChart
end KiwiLean.Speyer.Structure
