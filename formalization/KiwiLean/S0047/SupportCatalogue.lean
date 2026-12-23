import KiwiLean.S0047.SpechtCertificate
import KiwiLean.S0047.PartitionSums
import KiwiLean.S0047.PackedEnumeration
import Mathlib.Data.Nat.Choose.Multinomial

/-! A class prefix specified by the number of moved letters. Its literal enumerator uses only
partitions of degrees up to K, not all p(n) partitions; all unread centralizers have an
explicit factorial envelope computable in n+1 integer operations. -/
namespace KiwiLean.S0047
open Finset
noncomputable section

theorem mem_reducedCycleTypes_iff (n : ℕ) (u : Multiset ℕ) :
    u ∈ reducedCycleTypes n ↔ u.sum ≤ n ∧ ∀ i ∈ u, 2 ≤ i := by
  constructor
  · intro hu
    have e : ∃ g : Equiv.Perm (Fin n), g.cycleType = u := ⟨_,cycleRep_realizes hu⟩
    simpa only [Fintype.card_fin] using (Equiv.Perm.exists_with_cycleType_iff _).mp e
  · intro h
    obtain ⟨g,eg⟩ : ∃ g : Equiv.Perm (Fin n), g.cycleType = u :=
      (Equiv.Perm.exists_with_cycleType_iff _).mpr (by simpa only [Fintype.card_fin] using h)
    exact eg ▸ cycleType_mem g

/-- Only cycle partitions moving at most K letters. -/
def movedCut (n K : ℕ) : Finset (Multiset ℕ) :=
  (((List.range (min n K+1)).flatMap fun s => (quickPartitionRows s s).filter
    (fun v => decide (∀ i ∈ v, 2 ≤ i))).map (fun v : List ℕ => (v : Multiset ℕ))).toFinset

theorem mem_movedCut {n K : ℕ} (u : Multiset ℕ) :
    u ∈ movedCut n K ↔ u ∈ reducedCycleTypes n ∧ u.sum ≤ K := by
  simp only [movedCut,List.mem_toFinset,List.mem_map,List.mem_flatMap,
    List.mem_range,List.mem_filter,quickPartitionRows_eq,mem_partitionRows,decide_eq_true_eq,
    mem_reducedCycleTypes_iff]
  constructor
  · rintro ⟨v,⟨s,hs,hv,hm⟩,rfl⟩
    simp only [Multiset.sum_coe, Multiset.mem_coe]
    have := hv.1
    exact ⟨⟨by omega,hm⟩,by omega⟩
  · rintro ⟨⟨hn,hr⟩,hk⟩
    let l := u.sort (· ≥ ·)
    have he : (l : Multiset ℕ) = u := Multiset.sort_eq _ _
    have hl : l.sum = u.sum := by simpa using congrArg Multiset.sum he
    have hm (i : ℕ) (hi : i ∈ l) : 2 ≤ i := hr _ (he ▸ (show i ∈ (l : Multiset ℕ) from hi))
    refine ⟨l,⟨u.sum,by omega,⟨hl,?_,fun i hi => ⟨by have := hm i hi; omega,?_⟩⟩,hm⟩,he⟩
    · exact List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)
    · rw [←hl]; exact List.le_sum_of_mem hi

def centralizerDen (n : ℕ) (u : Multiset ℕ) : ℕ :=
  (n-u.sum).factorial * u.prod * ∏ j ∈ u.toFinset, (u.count j).factorial

theorem weight_mul_centralizerDen {n : ℕ} {u : Multiset ℕ} (hu : u ∈ reducedCycleTypes n) :
    classSize n u * centralizerDen n u = n.factorial := by
  let g := cycleRep n u
  have he : g.cycleType = u := cycleRep_realizes hu
  have hc := Equiv.Perm.card_isConj_mul_eq g
  rw [Equiv.Perm.card_isConj_eq g,Fintype.card_fin,he] at hc
  simpa only [classSize,centralizerDen, ite_eq_left ((mem_reducedCycleTypes_iff _ _).mp hu)] using hc

private theorem parts_prod_le (u : Multiset ℕ) : u.prod ≤ 2^u.sum := by
  induction u using Multiset.induction with
  | empty => simp
  | cons a u ih =>
    rw [Multiset.prod_cons,Multiset.sum_cons,pow_add]
    exact Nat.mul_le_mul (show a < 2 ^ a from Nat.lt_two_pow_self).le ih

private theorem card_twice_le (u : Multiset ℕ) (hu : ∀ i ∈ u, 2 ≤ i) : 2*u.card ≤ u.sum := by
  induction u using Multiset.induction with
  | empty => simp
  | cons a u ih =>
    have ha := hu a (Multiset.mem_cons_self _ _)
    have hj := ih (fun i hi => hu i (Multiset.mem_cons_of_mem hi))
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

theorem centralizerDen_le {n : ℕ} {u : Multiset ℕ} (hu : u ∈ reducedCycleTypes n) :
    centralizerDen n u ≤ (n-u.sum).factorial * 2^u.sum * (u.sum/2).factorial := by
  have hk := card_twice_le u ((mem_reducedCycleTypes_iff _ _).mp hu).2
  have hh : ∏ j ∈ u.toFinset, (u.count j).factorial ≤ u.card.factorial := by
    apply Nat.le_of_dvd (Nat.factorial_pos _)
    rw [←Multiset.toFinset_sum_count_eq u]
    exact Nat.prod_factorial_dvd_factorial_sum _ _
  have hf : u.card.factorial ≤ (u.sum/2).factorial := Nat.factorial_le (by omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (parts_prod_le u)) (hh.trans hf)

/-- Largest explicit factorial upper bound outside the chosen support cutoff. -/
def centralizerAfter (n K : ℕ) : ℕ :=
  ((range (n+1)).filter (K < ·)).sup fun s => (n-s).factorial * 2^s * (s/2).factorial

theorem weight_lower_after {n K : ℕ} {u : Multiset ℕ} (hu : u ∈ reducedCycleTypes n \ movedCut n K) :
    n.factorial ≤ classSize n u * centralizerAfter n K := by
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hu
  rw [mem_movedCut] at hn
  have hnot : ¬u.sum ≤ K := fun hle => hn ⟨hs,hle⟩
  have ht := ((mem_reducedCycleTypes_iff _ _).mp hs).1
  rw [←weight_mul_centralizerDen hs]
  apply Nat.mul_le_mul_left
  exact (centralizerDen_le hs).trans <| Finset.le_sup (f := fun s => (n-s).factorial*2^s*(s/2).factorial)
    (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩)

#print axioms mem_movedCut
#print axioms weight_lower_after
end
end KiwiLean.S0047
