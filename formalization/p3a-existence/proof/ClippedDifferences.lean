import PositiveRadialAsymptotic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
namespace KiwiLean.P3a
open scoped BigOperators

variable {ι J : Type*} [DecidableEq ι]

def clippedShift (a : ι → ℕ) (f : (ι → ℕ) → ℝ) (j : ι → ℕ) : ℝ := f (j-a)

def unitShift (S : Finset ι) (i : ι) : ℕ := if i∈S then 1 else 0

def clippedDifference (S : Finset ι) (f : (ι → ℕ) → ℝ) (j : ι → ℕ) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ)^T.card * f (j-unitShift T)

theorem clippedDifference_empty (f : (ι→ℕ)→ℝ) (j : ι→ℕ) :
    clippedDifference ∅ f j = f j := by
  have H : j-unitShift (∅ : Finset ι) = j := by funext i; simp [unitShift]
  simp [clippedDifference,H]

theorem clippedDifference_insert (S : Finset ι) (p : ι) (hp : p∉S)
    (f : (ι→ℕ)→ℝ) (j : ι→ℕ) :
    clippedDifference (insert p S) f j =
      clippedDifference S f j - clippedDifference S f (j-unitShift {p}) := by
  unfold clippedDifference
  rw [Finset.sum_powerset_insert hp,sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro T hT
  have hpT : p∉T := fun ht => hp (Finset.mem_powerset.mp hT ht)
  have he : j-unitShift (insert p T) = (j-unitShift {p})-unitShift T := by
    funext q
    change j q - unitShift (insert p T) q = (j q - unitShift {p} q)-unitShift T q
    by_cases h : q=p
    · subst q
      simp [unitShift,hpT]
    · simp [unitShift,h]
  rw [he,Finset.card_insert_of_notMem hpT,pow_succ]
  ring

theorem clippedDifference_commutes_shift (S : Finset ι) (a : ι→ℕ)
    (f : (ι→ℕ)→ℝ) (j : ι→ℕ) :
    clippedDifference S (clippedShift a f) j = clippedDifference S f (j-a) := by
  unfold clippedDifference clippedShift
  apply Finset.sum_congr rfl
  intro T _
  congr 2
  funext p
  change (j p-unitShift T p)-a p = (j p-a p)-unitShift T p
  omega

theorem clippedDifference_zero_face (S : Finset ι) (f : (ι→ℕ)→ℝ)
    (j : ι→ℕ) {p : ι} (hp : p∈S) (hj : j p=0) :
    clippedDifference S f j = 0 := by
  have hi : insert p (S.erase p) = S := Finset.insert_erase hp
  rw [← hi,clippedDifference_insert _ _ (Finset.notMem_erase _ _)]
  have he : j-unitShift {p}=j := by
    funext q
    change j q-unitShift {p} q=j q
    by_cases h : q=p
    · subst q; simp [unitShift,hj]
    · simp [unitShift,h]
  rw [he,sub_self]

theorem clippedDifference_linear_sum (S : Finset ι) (T : Finset J)
    (f : J → (ι→ℕ)→ℝ) (j : ι→ℕ) :
    clippedDifference S (fun x => ∑ i ∈ T, f i x) j =
      ∑ i ∈ T, clippedDifference S (f i) j := by
  simp only [clippedDifference, Finset.mul_sum]
  exact Finset.sum_comm

/-- After taking all mixed differences and shifting the index by one in
every coordinate, clipped shifts become ordinary convolution shifts. -/
theorem clippedDifference_shift_to_ordinary [Fintype ι] (f : (ι→ℕ)→ℝ)
    (a v : ι→ℕ) :
    clippedDifference Finset.univ (clippedShift a f) (v+1) =
      if a≤v then clippedDifference Finset.univ f (v-a+1) else 0 := by
  classical
  rw [clippedDifference_commutes_shift]
  by_cases h : a≤v
  · rw [ite_eq_left h]
    congr 1
    funext p
    have H : a p ≤ v p := h p
    change (v p+1)-a p = v p-a p+1
    omega
  · rw [ite_eq_right h]
    obtain ⟨p,hp⟩ : ∃ p, v p<a p := by
      by_contra! he
      exact h (fun p => he p)
    apply clippedDifference_zero_face _ _ _ (Finset.mem_univ p)
    change v p+1-a p=0
    omega

#print axioms clippedDifference_shift_to_ordinary
end KiwiLean.P3a
