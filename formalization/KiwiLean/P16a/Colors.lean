module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! A deterministic two-color selection lemma for thinning prime supports.
Colors can encode the tuple of buckets of all the later primes. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset

variable {ι V C : Type} [DecidableEq ι] [DecidableEq V] [DecidableEq C]

omit [DecidableEq ι] in
/-- Cauchy–Schwarz bounds the total sizes of subsets with small pairwise
intersections. The diagonal contributes just the sum of their sizes. -/
private theorem overlap_bound (U : Finset V) (J : Finset C) (Y : C → Finset V)
    (hy : ∀ i ∈ J, Y i ⊆ U) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ((Y i ∩ Y j).card : ℝ) ≤ r) :
    (∑ i ∈ J, ((Y i).card : ℝ))^2 ≤
      U.card * ((∑ i ∈ J, ((Y i).card : ℝ)) + (J.card:ℝ)^2 * r) := by
  let f (i : C) (x : V) := if x ∈ Y i then (1:ℝ) else 0
  let d (x : V) := ∑ i ∈ J, f i x
  have hd : ∑ x ∈ U, d x = ∑ i ∈ J, ((Y i).card : ℝ) := by
    unfold d
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    unfold f
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (hy i hi)]
  have he (i : C) (hi : i ∈ J) (j : C) :
      ∑ x ∈ U, f i x * f j x = ((Y i ∩ Y j).card : ℝ) := by
    have hs : Y i ∩ Y j ⊆ U := inter_subset_left.trans (hy i hi)
    rw [← inter_eq_right.mpr hs, ← filter_mem_eq_inter, ← sum_boole]
    refine sum_congr rfl fun x _ => ?_
    by_cases hxi : x ∈ Y i <;> simp [f,hxi]
  have hi (i : C) (hi : i ∈ J) :
      ∑ x ∈ U, ∑ j ∈ J, f i x * f j x ≤ (Y i).card + J.card * r := by
    rw [sum_comm]
    calc
      _ ≤ ∑ j ∈ J, ((if j = i then ((Y i).card:ℝ) else 0) + r) := by
        refine sum_le_sum fun j hj => ?_
        rw [he i hi j]
        by_cases hij : i = j
        · subst j
          simp [hr]
        · simpa [Ne.symm hij] using h i hi j hj hij
      _ = _ := by simp [sum_add_distrib,hi]
  have hs : ∑ x ∈ U, (d x)^2 ≤ (∑ i ∈ J, ((Y i).card : ℝ)) + (J.card:ℝ)^2 * r := by
    simp only [d, sq, sum_mul_sum]
    rw [sum_comm]
    apply (sum_le_sum hi).trans_eq
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_assoc]
  have hcs := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) d
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hd] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hs (by positivity))

private theorem overlap_contradiction {n v k T : ℝ} (hv : 0 < v) (hk : 0 < k)
    (hn : 4*v ≤ n) (hl : n - k*(n/(4*k)) ≤ T) (hu : T ≤ n)
    (hc : T^2 ≤ v * (T + k^2*(n^2/(16*v*k^2)))) : False := by
  have he : k*(n/(4*k)) = n/4 := by field_simp
  have he' : v * (T + k^2*(n^2/(16*v*k^2))) = v*T + n^2/16 := by
    field_simp
  have hp : 0 < n := by linarith
  have ht : 3*n/4 ≤ T := by linarith
  have hs := mul_self_le_mul_self (by positivity) ht
  nlinarith only [hc,he',hs,mul_le_mul_of_nonneg_left hu hv.le,
    mul_le_mul_of_nonneg_right hn hp.le,sq_pos_of_pos hp]

/-- Select at most two colors while retaining many repeated first endpoints.
If one color does not suffice, two color classes have a large overlap. -/
theorem two_colors (E : Finset ι) (x : ι → V) (c : ι → C) {v k : ℕ}
    (hv : 0 < v) (hk : 0 < k) (hx : (E.image x).card ≤ v)
    (hc : (E.image c).card ≤ k) (hn : 4*v ≤ E.card) :
    ∃ A ⊆ E, (A.image c).card ≤ 2 ∧
      min ((E.card:ℝ)/(4*k)) ((E.card:ℝ)^2/(16*v*k^2)) ≤
        (A.card:ℝ) - (A.image x).card := by
  let J := E.image c
  let U := E.image x
  let F (i : C) := E.filter fun e => c e = i
  let Y (i : C) := (F i).image x
  let n : ℝ := E.card
  let r : ℝ := n^2 / (16*v*k^2)
  have hsub (i : C) : F i ⊆ E := filter_subset _ _
  have hcolor (i : C) : (F i).image c ⊆ {i} := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    exact mem_singleton.mpr (mem_filter.mp he).2
  have hmass : ∑ i ∈ J, ((F i).card:ℝ) = n := by
    have hu : (E.filter fun e => c e ∈ J) = E :=
      filter_true_of_mem fun e he => mem_image_of_mem c he
    unfold F n
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, hu]
  by_contra! h
  have h₁ (i : C) (_ : i ∈ J) : ((F i).card:ℝ) - (Y i).card ≤ n / (4*k) := by
    have hcl : ((F i).image c).card ≤ 2 := (card_le_card (hcolor i)).trans (by simp)
    exact (h _ (hsub i) hcl).le.trans (min_le_left _ _)
  have h₂ (i : C) (_ : i ∈ J) (j : C) (_ : j ∈ J) (hne : i ≠ j) :
      ((Y i ∩ Y j).card : ℝ) ≤ r := by
    have hdis : Disjoint (F i) (F j) := disjoint_filter.mpr fun _ _ h₁ h₂ =>
      hne (h₁.symm.trans h₂)
    have hcl : ((F i ∪ F j).image c).card ≤ 2 := by
      rw [image_union]
      apply (card_union_le _ _).trans
      simpa using Nat.add_le_add (card_le_card (hcolor i)) (card_le_card (hcolor j))
    have hu : ((F i ∪ F j).card : ℝ) - ((F i ∪ F j).image x).card ≤ r :=
      (h _ (union_subset (hsub i) (hsub j)) hcl).le.trans (min_le_right _ _)
    rw [card_union_of_disjoint hdis, image_union] at hu
    have hci : (Y i).card ≤ (F i).card := card_image_le
    have hcj : (Y j).card ≤ (F j).card := card_image_le
    have he : (Y i ∩ Y j).card + (Y i ∪ Y j).card ≤ (F i).card + (F j).card := by
      rw [add_comm, card_union_add_card_inter]
      exact Nat.add_le_add hci hcj
    apply le_trans _ hu
    rw [le_sub_iff_add_le]
    exact_mod_cast he
  let T := ∑ i ∈ J, ((Y i).card:ℝ)
  have hr : 0 ≤ r := by unfold r n; positivity
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hn' : 4*(v:ℝ) ≤ n := by unfold n; exact_mod_cast hn
  apply overlap_contradiction (T := T) hv' hk' hn'
  · have hlo := sum_le_card_nsmul J _ _ h₁
    rw [sum_sub_distrib, hmass, nsmul_eq_mul] at hlo
    apply sub_le_comm.mp
    exact hlo.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by unfold n; positivity))
  · rw [← hmass]
    exact sum_le_sum fun _ _ => Nat.cast_le.mpr card_image_le
  · have hcs := overlap_bound U J Y (fun i _ => image_subset_image (hsub i)) hr h₂
    have ht : 0 ≤ T := sum_nonneg fun _ _ => Nat.cast_nonneg _
    apply hcs.trans
    exact mul_le_mul (Nat.cast_le.mpr hx) (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hc) _) hr))
      (add_nonneg ht (mul_nonneg (sq_nonneg _) hr)) hv'.le

end KiwiLean.P16a
