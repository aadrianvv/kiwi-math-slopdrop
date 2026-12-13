module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Complete boxes in a dense subset of a finite product. Sampling with
replacement, the probability of a complete box is at least the density
to the power of the box volume. A union bound removes repeated entries. -/
@[expose] public section

namespace KiwiLean.P16a
open Finset
open scoped BigOperators Classical
noncomputable section

namespace QuantileBox

/-- Jensen for a nonnegative function and a natural exponent. -/
private lemma jensen {α : Type} {S : Finset α} (hs : S.Nonempty)
    {f : α → ℝ} (hf : ∀ i ∈ S, 0 ≤ f i) (n : ℕ) :
    (𝔼 i ∈ S, f i)^n ≤ 𝔼 i ∈ S, (f i)^n := by
  let m := 𝔼 i ∈ S, f i
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [expect_const hs]
  rcases (expect_nonneg hf).eq_or_lt with he | hm
  · rw [← he,zero_pow hn.ne']
    exact expect_nonneg fun i hi => pow_nonneg (hf i hi) _
  have h (i : α) (hi : i ∈ S) :
      1 + n * (f i / m - 1) ≤ (f i)^n / m^n := by
    have hpos := div_nonneg (hf i hi) hm.le
    rw [← div_pow]
    simpa only [add_sub_cancel] using
      one_add_mul_le_pow (show -2 ≤ f i / m - 1 by linarith only [hpos]) n
  have hh := expect_le_expect h
  rw [expect_add_distrib,expect_const hs,← mul_expect,expect_sub_distrib,
    expect_const hs,← expect_div,← expect_div,show (𝔼 i ∈ S, f i) / m = 1 from div_self hm.ne',
    sub_self,mul_zero,add_zero] at hh
  exact (one_le_div (pow_pos hm n)).mp hh

variable {d s : ℕ}

private lemma split_expect {α : Type} (S : Fin (d+1) → Finset α)
    (f : (Fin (d+1) → α) → ℝ) :
    (𝔼 z ∈ Fintype.piFinset S, f z) =
      𝔼 a ∈ S 0, 𝔼 y ∈ Fintype.piFinset (fun i : Fin d => S i.succ), f (Fin.cons a y) := by
  symm
  rw [← expect_product']
  refine expect_equiv (Fin.consEquiv fun _ => α) ?_ (fun _ _ => rfl)
  rintro ⟨a,y⟩
  rw [mem_product,Fintype.mem_piFinset,Fintype.mem_piFinset]
  constructor
  · rintro ⟨ha,hy⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ha
    · simpa using hy j
  · intro h
    exact ⟨by simpa using h 0,fun j => by simpa using h j.succ⟩

private def draws (s : ℕ) (S : Finset ℕ) : Finset (Fin s → ℕ) :=
  Fintype.piFinset fun _ => S

private def score (f : (Fin d → ℕ) → ℝ) (x : Fin d → Fin s → ℕ) : ℝ :=
  ∏ r : Fin d → Fin s, f (fun i => x i (r i))

private lemma score_cons (f : (Fin (d+1) → ℕ) → ℝ)
    (a : Fin s → ℕ) (x : Fin d → Fin s → ℕ) :
    score f (Fin.cons a x) = score (fun y => ∏ i, f (Fin.cons (a i) y)) x := by
  unfold score
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Fin s)).prod_comp, Fintype.prod_prod_type,prod_comm]
  refine prod_congr rfl fun r _ => prod_congr rfl fun j _ => congrArg f ?_
  funext i
  refine Fin.cases ?_ (fun l => ?_) i <;> simp

private lemma empty_expect {α : Type} (S : Fin 0 → Finset α) (f : (Fin 0 → α) → ℝ) :
    (𝔼 x ∈ Fintype.piFinset S, f x) = f default := by
  have hne : (Fintype.piFinset S).Nonempty := Fintype.piFinset_nonempty.mpr (fun i => Fin.elim0 i)
  exact (expect_congr rfl fun i _ => congrArg f (Subsingleton.elim i default)).trans
    (expect_const hne (f default))

/-- Duplicate the initial coordinate s times. Jensen controls averaging
over the other coordinates, and then over the first s sampled values. -/
private lemma score_bound (s : ℕ) (S : Fin d → Finset ℕ) (hs : ∀ i, (S i).Nonempty)
    (f : (Fin d → ℕ) → ℝ) (hf : ∀ z, 0 ≤ f z) :
    (𝔼 z ∈ Fintype.piFinset S, f z)^(s^d) ≤
      𝔼 x ∈ Fintype.piFinset (fun i => draws s (S i)), score f x := by
  induction d with
  | zero =>
    rw [empty_expect,empty_expect,pow_zero,pow_one,score,Fintype.prod_unique]
    exact le_of_eq (congrArg f (Subsingleton.elim ..))
  | succ d ih =>
    let T (i : Fin d) := S i.succ
    let G (a : Fin s → ℕ) (y : Fin d → ℕ) := ∏ j, f (Fin.cons (a j) y)
    have hG (a : Fin s → ℕ) (y : Fin d → ℕ) : 0 ≤ G a y := prod_nonneg fun _ _ => hf _
    have ht : (Fintype.piFinset T).Nonempty := Fintype.piFinset_nonempty.mpr fun i => hs _
    have hd : (draws s (S 0)).Nonempty := Fintype.piFinset_nonempty.mpr fun _ => hs _
    have hfirst : (𝔼 z ∈ Fintype.piFinset S, f z)^s ≤
        𝔼 a ∈ draws s (S 0), 𝔼 y ∈ Fintype.piFinset T, G a y := by
      rw [split_expect,expect_comm]
      refine (jensen ht (fun y _ => expect_nonneg fun a _ => hf (Fin.cons a y)) s).trans ?_
      rw [expect_comm (draws s (S 0))]
      exact le_of_eq (expect_congr rfl fun y _ => expect_pow _ _ _)
    rw [pow_succ',pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg (expect_nonneg (fun z _ => hf z)) s)
      hfirst _).trans ?_
    refine (jensen hd (fun a _ => expect_nonneg fun y _ => hG a y) _).trans ?_
    rw [split_expect (fun i => draws s (S i))]
    refine expect_le_expect fun a _ => (ih T (fun i => hs _) (G a) (hG a)).trans ?_
    exact le_of_eq (expect_congr rfl fun x _ => (score_cons f a x).symm)

private def bad (x : Fin s → ℕ) : ℝ := if Function.Injective x then 0 else 1

private lemma bad_nonneg (x : Fin s → ℕ) : 0 ≤ bad x := by unfold bad; split <;> norm_num

/-- At each new draw there are at most s forbidden values from the
previous s draws. -/
private lemma repeat_bound {S : Finset ℕ} (hS : S.Nonempty) (s : ℕ) :
    (𝔼 x ∈ draws s S, bad x) ≤ ((s:ℝ)*(s-1)/2) / S.card := by
  have hc : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  induction s with
  | zero =>
    rw [draws,empty_expect]
    simp [bad,Function.injective_of_subsingleton]
  | succ s ih =>
    have hne : (Fintype.piFinset (fun _ : Fin s => S)).Nonempty := Fintype.piFinset_nonempty.mpr fun _ => hS
    have hstep (y : Fin s → ℕ) : (𝔼 a ∈ S, bad (Fin.cons a y)) ≤ bad y + s / (S.card:ℝ) := by
      let F := univ.image y
      have hl (a : ℕ) : bad (Fin.cons a y) ≤ bad y + if a ∈ F then (1:ℝ) else 0 := by
        by_cases ha : a ∈ Set.range y
        · have ha' : a ∈ F := by simpa [F,Set.mem_range] using ha
          rw [ite_eq_left ha']
          unfold bad
          rw [ite_eq_right (show ¬ Function.Injective (Fin.cons a y) from fun h => (Fin.cons_injective_iff.mp h).1 ha)]
          exact le_add_of_nonneg_left (bad_nonneg y)
        · have ha' : a ∉ F := by simpa [F,Set.mem_range] using ha
          simp [bad,Fin.cons_injective_iff,ha,ha']
      refine (expect_le_expect (fun a _ => hl a)).trans ?_
      rw [expect_add_distrib,expect_const hS,expect_eq_sum_div_card,sum_boole]
      have hcard : (S.filter fun a => a ∈ F).card ≤ s := by
        rw [filter_mem_eq_inter]
        exact (card_le_card inter_subset_right).trans (card_image_le.trans (by simp))
      exact add_le_add_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hc.le) _
    rw [draws,split_expect,expect_comm]
    refine (expect_le_expect (fun y _ => hstep y)).trans ?_
    rw [expect_add_distrib,expect_const hne]
    refine (add_le_add_left ih _).trans ?_
    rw [← add_div,Nat.cast_succ]
    exact le_of_eq (by ring)

private lemma repeats {S : Fin d → Finset ℕ} {X : ℝ}
    (hS : ∀ i, (S i).Nonempty) (hX : 0 < X) (hl : ∀ i, X ≤ (S i).card) (s : ℕ) :
    (𝔼 x ∈ Fintype.piFinset (fun i => draws s (S i)), ∑ i, bad (x i)) ≤
      d * ((s:ℝ)*(s-1)/2) / X := by
  induction d with
  | zero => simp
  | succ d ih =>
    let T (i : Fin d) := S i.succ
    have ht (i : Fin d) : (T i).Nonempty := hS _
    have hd : (draws s (S 0)).Nonempty := Fintype.piFinset_nonempty.mpr fun _ => hS _
    have hn : (Fintype.piFinset (fun i : Fin d => draws s (S i.succ))).Nonempty :=
      Fintype.piFinset_nonempty.mpr fun _ => Fintype.piFinset_nonempty.mpr fun _ => hS _
    have hs : 0 ≤ (s:ℝ)*(s-1)/2 := by
      rcases Nat.eq_zero_or_pos s with rfl | hp
      · norm_num
      · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.one_le_cast.mpr hp))) (by norm_num)
    have h0 := (repeat_bound (hS 0) s).trans
      (div_le_div_of_nonneg_left hs hX (hl 0))
    rw [split_expect]
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,expect_add_distrib,expect_const hn,
      expect_const hd]
    refine (add_le_add h0 (ih ht fun _ => hl _)).trans_eq ?_
    push_cast
    ring

end QuantileBox

open QuantileBox

/-- A positive density large enough to beat the probability of a
collision yields a product of s-element subsets in all d coordinates.
This also covers the binary case s = 2. -/
theorem quantile_box_pairs {d s : ℕ} {S : Fin d → Finset ℕ}
    {E : Finset (Fin d → ℕ)} {X : ℝ} (hS : ∀ i, (S i).Nonempty)
    (hE : E ⊆ Fintype.piFinset S) (hX : 0 < X) (hl : ∀ i, X ≤ (S i).card)
    (h : (d:ℝ) * (s*(s-1)/2) < ((E.card:ℝ) / (∏ i, ((S i).card:ℝ)))^(s^d) * X) :
    ∃ T : Fin d → Finset ℕ, (∀ i, T i ⊆ S i ∧ (T i).card = s) ∧ Fintype.piFinset T ⊆ E := by
  let f (z : Fin d → ℕ) := if z ∈ E then (1:ℝ) else 0
  have hf (z) : 0 ≤ f z := by unfold f; split <;> norm_num
  have hdens : (𝔼 z ∈ Fintype.piFinset S, f z) = (E.card:ℝ)/(∏ i, ((S i).card:ℝ)) := by
    unfold f
    rw [expect_eq_sum_div_card,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hE,
      Fintype.card_piFinset,Nat.cast_prod]
  rw [← hdens] at h
  have hlt := (repeats hS hX hl s).trans_lt
    (((div_lt_iff₀ hX).mpr h).trans_le (score_bound s S hS f hf))
  obtain ⟨x,hx,hgood⟩ := exists_lt_of_expect_lt_expect hlt
  have hpos := (sum_nonneg (s := univ) (fun i _ => bad_nonneg (x i))).trans_lt hgood
  have hle : score f x ≤ 1 := prod_le_one₀ (fun _ _ => hf _) fun _ _ => by
    unfold f
    split <;> norm_num
  have hinj (i : Fin d) : Function.Injective (x i) := by
    by_contra hno
    have hh := single_le_sum (s := univ) (f := fun i => bad (x i))
      (fun i _ => bad_nonneg (x i)) (mem_univ i)
    rw [bad,ite_eq_right hno] at hh
    exact hle.not_gt (hh.trans_lt hgood)
  let T (i : Fin d) := univ.image (x i)
  refine ⟨T,fun i => ⟨?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hx i) j
  · rw [show T i = _ from rfl,card_image_of_injective _ (hinj i),card_univ,Fintype.card_fin]
  · intro y hy
    have hr (i : Fin d) : ∃ j, x i j = y i := by
      obtain ⟨j,_,he⟩ := mem_image.mp (Fintype.mem_piFinset.mp hy i)
      exact ⟨j,he⟩
    choose r he using hr
    by_contra hno
    have hz : f (fun i => x i (r i)) = 0 := by rw [funext he]; exact ite_eq_right hno
    exact hpos.ne' (prod_eq_zero (mem_univ r) hz)

/-- A positive density large enough to beat the probability of a
collision yields a product of s-element subsets in all d coordinates.
This also covers the binary case s = 2. -/
theorem quantile_box {d s : ℕ} {S : Fin d → Finset ℕ}
    {E : Finset (Fin d → ℕ)} {X : ℝ} (hS : ∀ i, (S i).Nonempty)
    (hE : E ⊆ Fintype.piFinset S) (hX : 0 < X) (hl : ∀ i, X ≤ (S i).card)
    (h : (d:ℝ) * s^2 < ((E.card:ℝ) / (∏ i, ((S i).card:ℝ)))^(s^d) * X) :
    ∃ T : Fin d → Finset ℕ, (∀ i, T i ⊆ S i ∧ (T i).card = s) ∧ Fintype.piFinset T ⊆ E := by
  apply quantile_box_pairs hS hE hX hl
  have h₀ : (s:ℝ)*(s-1)/2 ≤ (s:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
  exact (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg d)).trans_lt h

/-- Two samples per coordinate give collision probability at most d/X. -/
theorem quantile_binary_box {d : ℕ} {S : Fin d → Finset ℕ}
    {E : Finset (Fin d → ℕ)} {X : ℝ} (hS : ∀ i, (S i).Nonempty)
    (hE : E ⊆ Fintype.piFinset S) (hX : 0 < X) (hl : ∀ i, X ≤ (S i).card)
    (h : (d:ℝ) < ((E.card:ℝ) / (∏ i, ((S i).card:ℝ)))^(2^d) * X) :
    ∃ T : Fin d → Finset ℕ, (∀ i, T i ⊆ S i ∧ (T i).card = 2) ∧ Fintype.piFinset T ⊆ E := by
  apply quantile_box_pairs hS hE hX hl
  norm_num
  exact h

end
end KiwiLean.P16a
