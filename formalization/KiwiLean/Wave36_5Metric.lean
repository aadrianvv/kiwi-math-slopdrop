import KiwiLean.Wave36_5Kendall
import Mathlib.Order.Hom.Set
import Mathlib.Order.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

namespace KiwiLean.Wave36_5Metric
open Finset SimpleGraph
open KiwiLean.Wave36_5Kendall KiwiLean.Wave36_5Induction

theorem exists_descent {n : ℕ} (p : P n) (hp : p ≠ 1) :
    ∃ i : Fin n, p i.succ < p i.castSucc := by
  by_contra! h
  have E : StrictMono p := Fin.strictMono_iff_lt_succ.mpr (fun i =>
    (h i).lt_of_ne (by
      intro he
      have hh := congrArg Fin.val (p.injective he)
      simp at hh))
  let I : Fin (n+1) ≃o Fin (n+1) := ⟨p,fun {a b} => E.le_iff_le⟩
  have hI : I = OrderIso.refl _ := Subsingleton.elim _ _
  apply hp
  apply Equiv.ext
  intro j
  exact DFunLike.congr_fun hI j

private theorem swap_order_preserve {n : ℕ} (i : Fin n) (x y : Fin (n+1))
    (hxy : ¬ (x=i.castSucc ∧ y=i.succ)) (hyx : ¬ (x=i.succ ∧ y=i.castSucc)) :
    adjSwap i x < adjSwap i y ↔ x < y := by
  by_cases hx : x=i.castSucc <;> by_cases hy : y=i.castSucc <;>
    by_cases hz : x=i.succ <;> by_cases ht : y=i.succ <;>
    simp_all [adjSwap,Equiv.swap_apply_def,Fin.ext_iff] <;>
    (try simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at *) <;> omega

theorem same_order_outside_swap {n : ℕ} (p : P n) (i : Fin n) (q : Fin (n+1) × Fin (n+1))
    (h₁ : q ≠ (p i.castSucc,p i.succ)) (h₂ : q ≠ (p i.succ,p i.castSucc)) :
    orderBits p q = orderBits (p*adjSwap i) q := by
  have e₁ : ¬ (p.symm q.1=i.castSucc ∧ p.symm q.2=i.succ) := by
    rintro ⟨hl,hr⟩
    exact h₁ (Prod.ext (by rw [← hl,p.apply_symm_apply]) (by rw [← hr,p.apply_symm_apply]))
  have e₂ : ¬ (p.symm q.1=i.succ ∧ p.symm q.2=i.castSucc) := by
    rintro ⟨hl,hr⟩
    exact h₂ (Prod.ext (by rw [← hl,p.apply_symm_apply]) (by rw [← hr,p.apply_symm_apply]))
  have s := swap_order_preserve i (p.symm q.1) (p.symm q.2) e₁ e₂
  have es : (adjSwap i).symm = adjSwap i := by simp [adjSwap]
  unfold orderBits
  change decide (p.symm q.1 < p.symm q.2) =
    decide ((adjSwap i).symm (p.symm q.1) < (adjSwap i).symm (p.symm q.2))
  simp only [es,s]

noncomputable def discrepancy {n : ℕ} (p : P n) : Finset (Fin (n+1) × Fin (n+1)) :=
  univ.filter (fun q => orderBits (1 : P n) q ≠ orderBits p q)

theorem discrepancy_descent {n : ℕ} (p : P n) (i : Fin n)
    (hi : p i.succ < p i.castSucc) :
    discrepancy (p*adjSwap i) =
      discrepancy p \ { (p i.castSucc,p i.succ), (p i.succ,p i.castSucc) } := by
  classical
  ext q
  simp only [discrepancy, mem_sdiff,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  by_cases h : q=(p i.castSucc,p i.succ)
  · subst q
    simp only [eq_self, true_or, not_true_eq_false, and_false, iff_false, not_ne_iff]
    change decide (p i.castSucc < p i.succ) = decide ((adjSwap i).symm (p.symm (p i.castSucc)) < (adjSwap i).symm (p.symm (p i.succ)))
    have ne : ¬ i.succ < i.castSucc := by change ¬ i.val+1 < i.val; omega
    simp [adjSwap,ne,not_lt_of_ge hi.le]
  by_cases h' : q=(p i.succ,p i.castSucc)
  · subst q
    simp only [eq_self, or_true, not_true_eq_false, and_false, iff_false, not_ne_iff]
    change decide (p i.succ < p i.castSucc) = decide ((adjSwap i).symm (p.symm (p i.succ)) < (adjSwap i).symm (p.symm (p i.castSucc)))
    have lt : i.castSucc < i.succ := by change i.val < i.val+1; omega
    simp [adjSwap,lt,hi]
  · have E := same_order_outside_swap p i q h h'
    simp [E,h,h']


theorem discrepancy_descent_card {n : ℕ} (p : P n) (i : Fin n)
    (hi : p i.succ < p i.castSucc) :
    (discrepancy (p*adjSwap i)).card + 2 = (discrepancy p).card := by
  classical
  let a := (p i.castSucc,p i.succ)
  let b := (p i.succ,p i.castSucc)
  have ne : a ≠ b := fun he => hi.ne (congrArg Prod.snd he)
  have lt : i.castSucc < i.succ := by change i.val < i.val+1; omega
  have ha : a ∈ discrepancy p := by
    change a ∈ univ.filter (fun q => orderBits (1 : P n) q ≠ orderBits p q)
    rw [mem_filter]
    refine ⟨mem_univ _,?_⟩
    change decide (p i.castSucc < p i.succ) ≠ decide (p.symm (p i.castSucc) < p.symm (p i.succ))
    simp [lt,not_lt_of_ge hi.le]
  have hb : b ∈ discrepancy p := by
    change b ∈ univ.filter (fun q => orderBits (1 : P n) q ≠ orderBits p q)
    rw [mem_filter]
    refine ⟨mem_univ _,?_⟩
    change decide (p i.succ < p i.castSucc) ≠ decide (p.symm (p i.succ) < p.symm (p i.castSucc))
    simp [hi,not_lt_of_ge lt.le]
  have H : ({a,b}:Finset _) ⊆ discrepancy p := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact ha
    · exact hb
  have hp := card_sdiff_add_card_eq_card H
  have c : ({a,b}:Finset _).card=2 := by simp [ne]
  rw [discrepancy_descent p i hi]
  exact (by simpa only [c] using hp)

theorem sorting_walk {n : ℕ} (p : P n) :
    ∃ w : (swapGraph n).Walk p 1, 2*w.length = (discrepancy p).card := by
  by_cases hp : p = 1
  · subst p
    refine ⟨.nil,?_⟩
    simp [discrepancy]
  · obtain ⟨i,hi⟩ := exists_descent p hp
    have H := discrepancy_descent_card p i hi
    have hlt : (discrepancy (p*adjSwap i)).card < (discrepancy p).card := by omega
    obtain ⟨w,hw⟩ := sorting_walk (p*adjSwap i)
    refine ⟨.cons ⟨i,rfl⟩ w,?_⟩
    change 2*(w.length+1) = _
    omega
termination_by (discrepancy p).card

theorem graph_dist_to_one {n : ℕ} (p : P n) :
    2*(swapGraph n).dist p 1 = (discrepancy p).card := by
  obtain ⟨w,hw⟩ := sorting_walk p
  obtain ⟨u,hu⟩ := (swapGraph_connected n).exists_walk_length_eq_dist p 1
  have hL := hamming_walk_le u
  rw [hammingDist_comm,hu] at hL
  change (discrepancy p).card ≤ _ at hL
  have hU := (swapGraph n).dist_le w
  omega

#print axioms graph_dist_to_one

noncomputable def wordSquare {n : ℕ} (p : P n) : ℝ :=
  ∑ j : Fin (n+1), ((p j).val - (j.val:ℝ))^2

theorem wordSquare_swap {n : ℕ} (p : P n) (i : Fin n) :
    wordSquare p - wordSquare (p*adjSwap i) =
      2*((p i.castSucc).val-(p i.succ).val : ℝ) := by
  classical
  let j := i.castSucc
  let k := i.succ
  have hjk : j ≠ k := by
    intro e
    have H := congrArg Fin.val e
    change i.val = i.val+1 at H
    omega
  let S := (univ.erase j).erase k
  have hk : k ∈ (univ : Finset _).erase j := by simp [hjk.symm]
  have sumE (g : Fin (n+1) → ℝ) : (∑ z, g z) = ∑ z ∈ S, g z + g k + g j := by
    rw [sum_erase_add _ _ hk,sum_erase_add _ _ (mem_univ j)]
  unfold wordSquare
  rw [sumE (fun z => ((p z).val-(z.val:ℝ))^2),sumE (fun z => (((p*adjSwap i) z).val-(z.val:ℝ))^2)]
  have he : (∑ z ∈ S, (((p*adjSwap i) z).val-(z.val:ℝ))^2) =
      ∑ z ∈ S, ((p z).val-(z.val:ℝ))^2 := by
    apply sum_congr rfl
    intro z hz
    obtain ⟨hz₁,hz₂⟩ := mem_erase.mp hz
    rw [Equiv.Perm.mul_apply,show adjSwap i z = z from
      Equiv.swap_apply_of_ne_of_ne (ne_of_mem_erase hz₂) hz₁]
  rw [he]
  simp only [Equiv.Perm.mul_apply,j,k,adjSwap,Equiv.swap_apply_left,Equiv.swap_apply_right,
    Fin.val_succ,Fin.val_castSucc,Nat.cast_succ]
  ring

noncomputable def gapWeight {n : ℕ} (q : Fin (n+1) × Fin (n+1)) : ℝ :=
  |(q.1.val:ℝ)-q.2.val|

theorem discrepancy_weight_swap {n : ℕ} (p : P n) (i : Fin n)
    (hi : p i.succ < p i.castSucc) :
    (∑ q ∈ discrepancy p, gapWeight q) -
      (∑ q ∈ discrepancy (p*adjSwap i), gapWeight q) =
      2*((p i.castSucc).val-(p i.succ).val : ℝ) := by
  classical
  let a := (p i.castSucc,p i.succ)
  let b := (p i.succ,p i.castSucc)
  have ne : a ≠ b := fun he => hi.ne (congrArg Prod.snd he)
  have lt : i.castSucc < i.succ := by change i.val < i.val+1; omega
  have ha : a ∈ discrepancy p := by
    change a ∈ univ.filter (fun q => orderBits (1 : P n) q ≠ orderBits p q)
    rw [mem_filter]
    refine ⟨mem_univ _,?_⟩
    change decide (p i.castSucc < p i.succ) ≠ decide (p.symm (p i.castSucc) < p.symm (p i.succ))
    simp [lt,not_lt_of_ge hi.le]
  have hb : b ∈ discrepancy p := by
    change b ∈ univ.filter (fun q => orderBits (1 : P n) q ≠ orderBits p q)
    rw [mem_filter]
    refine ⟨mem_univ _,?_⟩
    change decide (p i.succ < p i.castSucc) ≠ decide (p.symm (p i.succ) < p.symm (p i.castSucc))
    simp [hi,not_lt_of_ge lt.le]
  have H : ({a,b}:Finset _) ⊆ discrepancy p := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact ha
    · exact hb
  rw [discrepancy_descent p i hi]
  have E := sum_sdiff (f:=gapWeight) H
  have Hlt : ((p i.succ).val : ℝ) < (p i.castSucc).val := by exact_mod_cast hi
  have EZ : (∑ q ∈ ({a,b}:Finset _), gapWeight q) =
      2*((p i.castSucc).val-(p i.succ).val:ℝ) := by
    simp [ne,gapWeight,a,b,abs_of_pos (sub_pos.mpr Hlt),abs_of_neg (sub_neg.mpr Hlt)]
    ring
  rw [EZ] at E
  linarith

/-- Spearman's squared displacement equals the sum of the value-spans of
the ordered discordant pairs (both orientations of each inversion). -/
theorem wordSquare_eq_weighted_discrepancy {n : ℕ} (p : P n) :
    wordSquare p = ∑ q ∈ discrepancy p, gapWeight q := by
  by_cases hp : p = 1
  · subst p
    simp [wordSquare,discrepancy,Equiv.Perm.one_apply]
  · obtain ⟨i,hi⟩ := exists_descent p hp
    have H := discrepancy_descent_card p i hi
    have hlt : (discrepancy (p*adjSwap i)).card < (discrepancy p).card := by omega
    have ih := wordSquare_eq_weighted_discrepancy (p*adjSwap i)
    have h₁ := wordSquare_swap p i
    have h₂ := discrepancy_weight_swap p i hi
    linarith
termination_by (discrepancy p).card

#print axioms wordSquare_eq_weighted_discrepancy

def leftMulGraph {n : ℕ} (a : P n) : swapGraph n →g swapGraph n where
  toFun p := a*p
  map_rel' := by
    rintro p q ⟨i,rfl⟩
    exact ⟨i,(mul_assoc _ _ _).symm⟩

theorem graph_dist_left {n : ℕ} (a p q : P n) :
    (swapGraph n).dist (a*p) (a*q) = (swapGraph n).dist p q := by
  have H (a p q : P n) : (swapGraph n).dist (a*p) (a*q) ≤ (swapGraph n).dist p q := by
    obtain ⟨w,hw⟩ := (swapGraph_connected n).exists_walk_length_eq_dist p q
    have le := (swapGraph n).dist_le (w.map (leftMulGraph a))
    simpa [leftMulGraph,hw] using le
  have h := H a⁻¹ (a*p) (a*q)
  simp only [inv_mul_cancel_left] at h
  exact le_antisymm (H a p q) h

noncomputable def inversions {n : ℕ} (p : P n) : Finset (Fin (n+1) × Fin (n+1)) :=
  univ.filter (fun q => q.1<q.2 ∧ p q.2 < p q.1)

theorem discrepancy_eq_inversions {n : ℕ} (p : P n) :
    discrepancy p = inversions p.symm ∪
      (inversions p.symm).map (Equiv.prodComm _ _).toEmbedding := by
  classical
  ext q
  simp only [discrepancy,inversions, mem_filter,mem_union,mem_univ,true_and,mem_map,Equiv.toEmbedding_apply]
  have e : (∃ z, (z.1<z.2 ∧ p.symm z.2 < p.symm z.1) ∧ Prod.swap z=q) ↔
      q.2<q.1 ∧ p.symm q.1 < p.symm q.2 := by
    constructor
    · rintro ⟨z,h,hq⟩
      subst q
      exact h
    · intro h
      exact ⟨q.swap,h,by simp⟩
  change _ ↔ _ ∨ (∃ z, (z.1<z.2 ∧ p.symm z.2 < p.symm z.1) ∧ Prod.swap z=q)
  rw [e]
  change (decide (q.1<q.2) ≠ decide (p.symm q.1 < p.symm q.2)) ↔ _
  rcases lt_trichotomy q.1 q.2 with hh | hh | hh
  · have ne : p.symm q.1 ≠ p.symm q.2 := p.symm.injective.ne hh.ne
    rcases lt_or_gt_of_ne ne with ht | ht
    · simp [hh,ht,not_lt_of_ge hh.le,not_lt_of_ge ht.le]
    · simp [hh,ht,not_lt_of_ge hh.le,not_lt_of_ge ht.le]
  · have he : p.symm q.1 = p.symm q.2 := congrArg p.symm hh
    simp [hh]
  · have ne : p.symm q.1 ≠ p.symm q.2 := p.symm.injective.ne hh.ne.symm
    rcases lt_or_gt_of_ne ne with ht | ht
    · simp [hh,ht,not_lt_of_ge hh.le,not_lt_of_ge ht.le]
    · simp [hh,ht,not_lt_of_ge hh.le,not_lt_of_ge ht.le]

theorem inversions_swap_disjoint {n : ℕ} (p : P n) :
    Disjoint (inversions p) ((inversions p).map (Equiv.prodComm _ _).toEmbedding) := by
  classical
  apply Finset.disjoint_left.mpr
  intro q hq hq'
  have ee : q.1<q.2 := ((mem_filter.mp hq).2).1
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hq'
  exact (not_lt_of_ge (((mem_filter.mp hz).2).1.le)) ee

theorem graph_dist_eq_inversions {n : ℕ} (p : P n) :
    (swapGraph n).dist p 1 = (inversions p.symm).card := by
  have H := graph_dist_to_one p
  rw [discrepancy_eq_inversions,card_union_of_disjoint (inversions_swap_disjoint p.symm),card_map] at H
  omega

theorem wordSquare_eq_inversion_spans {n : ℕ} (p : P n) :
    wordSquare p = 2*∑ q ∈ inversions p.symm, ((q.2.val:ℝ)-q.1.val) := by
  rw [wordSquare_eq_weighted_discrepancy,discrepancy_eq_inversions,
    sum_union (inversions_swap_disjoint p.symm),sum_map]
  have e : (∑ x ∈ inversions p.symm, gapWeight ((Equiv.prodComm _ _).toEmbedding x)) =
      ∑ x ∈ inversions p.symm, gapWeight x := by
    apply sum_congr rfl
    intro x _
    exact abs_sub_comm _ _
  rw [e,two_mul]
  have H : (∑ q ∈ inversions p.symm, gapWeight q) =
      ∑ q ∈ inversions p.symm, ((q.2.val:ℝ)-q.1.val) := by
    apply sum_congr rfl
    intro q hq
    have hN : q.1.val ≤ q.2.val := ((mem_filter.mp hq).2).1.le
    have hR : (q.1.val:ℝ) ≤ q.2.val := by exact_mod_cast hN
    unfold gapWeight
    rw [abs_of_nonpos (sub_nonpos.mpr hR)]
    ring
  rw [H]

#print axioms graph_dist_eq_inversions
#print axioms wordSquare_eq_inversion_spans
end KiwiLean.Wave36_5Metric
