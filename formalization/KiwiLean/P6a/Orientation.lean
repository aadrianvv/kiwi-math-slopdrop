module

public import KiwiLean.P6a.Mismatch

/-! Transfer from undirected edit distance to oriented edit distance.
For layers, choose comparable representatives with small individual error.
For chains, restrict a linear extension to each part. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V]

variable [PartialOrder V]

namespace Orientation

private def bad (c : V → I) (x : V) : Finset V :=
  univ.filter (fun y => ¬ ((compGraph V).Adj x y ↔ c x ≠ c y))

private lemma good_iff {c : V → I} {x y : V} :
    y ∉ bad c x ↔ ((x < y ∨ y < x) ↔ c x ≠ c y) := by
  simp [bad]

private lemma bad_total (c : V → I) :
    ∑ x, ((bad c x).card : ℝ) =
      (mismatch (compGraph V).Adj (fun x y => c x ≠ c y) : ℝ) := by
  unfold bad mismatch differences
  simp only [← sum_boole, Fintype.sum_prod_type]

variable [Fintype I]

private lemma union_bound (c : V → I) (r : I → V)
    (s : Finset I) {B : ℝ} (hb : 0 ≤ B)
    (hr : ∀ i ∈ s, ((bad c (r i)).card : ℝ) ≤ B) :
    ((s.biUnion (fun i => bad c (r i))).card : ℝ) ≤ Fintype.card I * B := by
  have h := s.sum_le_card_nsmul (fun i => ((bad c (r i)).card : ℝ)) B hr
  rw [nsmul_eq_mul] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ s)) hb))
  exact_mod_cast card_biUnion_le

omit [Fintype I] in
private lemma markov (c : V → I) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hn : 0 < (Fintype.card V : ℝ))
    (hedit : (mismatch (compGraph V).Adj (fun x y => c x ≠ c y) : ℝ) ≤
      δ * (Fintype.card V : ℝ)^2) :
    (#{x | 2 * δ * Fintype.card V / a < ((bad c x).card : ℝ)} : ℝ) ≤ a * Fintype.card V / 2 := by
  let B : ℝ := 2 * δ * Fintype.card V / a
  let H := univ.filter (fun x => B < ((bad c x).card : ℝ))
  have h := H.card_nsmul_le_sum (fun x => ((bad c x).card : ℝ)) B
    (fun _ hx => (mem_filter.mp hx).2.le)
  rw [nsmul_eq_mul] at h
  apply le_of_mul_le_mul_right _ (show 0 < B by unfold B; positivity)
  refine h.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ H)
    (fun _ _ _ => Nat.cast_nonneg _)).trans ?_)
  rw [bad_total]
  refine hedit.trans_eq ?_
  unfold B
  field_simp

variable [DecidableEq I]

private lemma representatives [Nonempty V] (c : V → I) (s : Finset I)
    {B A : ℝ} (hb : 0 ≤ B)
    (hbad : (#{x | B < ((bad c x).card : ℝ)} : ℝ) ≤ A / 2)
    (hsmall : Fintype.card I * B < A / 2)
    (hsize : ∀ i, A ≤ (#{x | c x = i} : ℝ)) :
    ∃ r : I → V, (∀ i ∈ s, c (r i) = i) ∧
      (∀ i ∈ s, ((bad c (r i)).card : ℝ) ≤ B) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i < r j ∨ r j < r i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨r,hc,hr,ho⟩ := ih
    let H := univ.filter (fun x => B < ((bad c x).card : ℝ))
    let U := s.biUnion (fun j => bad c (r j))
    have hu : ((H ∪ U).card : ℝ) < A := by
      have huu : ((H ∪ U).card : ℝ) ≤ (H.card : ℝ) + (U.card : ℝ) :=
        by exact_mod_cast card_union_le H U
      exact huu.trans_lt ((add_lt_add_of_le_of_lt hbad
        ((union_bound c r s hb hr).trans_lt hsmall)).trans_eq (add_halves A))
    obtain ⟨x,hx,hxu⟩ := exists_mem_notMem_of_card_lt_card
      (Nat.cast_lt.mp (hu.trans_le (hsize i)))
    have hxi := (mem_filter.mp hx).2
    have hxb : ((bad c x).card : ℝ) ≤ B :=
      le_of_not_gt fun h => hxu (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hxr (j : I) (hj : j ∈ s) : r j < x ∨ x < r j := by
      have hg : x ∉ bad c (r j) := fun h =>
        hxu (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,h⟩))
      apply (good_iff.mp hg).mpr
      rw [hc j hj,hxi]
      exact fun he => hi (he ▸ hj)
    let r' := Function.update r i x
    have he (j) (hj : j ∈ s) : r' j = r j :=
      Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
    have hei : r' i = x := Function.update_self ..
    refine ⟨r', ?_, ?_, ?_⟩
    · rw [forall_mem_insert,hei]
      exact ⟨hxi,fun j hj => by rw [he j hj, hc j hj]⟩
    · rw [forall_mem_insert,hei]
      exact ⟨hxb,fun j hj => by rw [he j hj]; exact hr j hj⟩
    · intro j hji l hli hjl
      rcases mem_insert.mp hji with rfl | hj <;> rcases mem_insert.mp hli with rfl | hl
      · exact (hjl rfl).elim
      · rw [hei, he l hl]
        exact (hxr l hl).symm
      · rw [hei, he j hj]
        exact hxr j hj
      · rw [he j hj, he l hl]
        exact ho j hj l hl hjl
omit [Fintype I] [DecidableEq I] in
private lemma transfer_lt {c : V → I} {r : I → V}
    (hc : ∀ i, c (r i) = i) (ho : ∀ i j, i ≠ j → r i < r j ∨ r j < r i)
    {x y : V} (hx : ∀ i, x ∉ bad c (r i)) (hy : ∀ i, y ∉ bad c (r i))
    (hne : c x ≠ c y) (hlt : x < y) : r (c x) < r (c y) := by
  have ha : r (c x) < y := by
    refine ((good_iff.mp (hy (c x))).mpr (by rw [hc]; exact hne)).resolve_right fun h => ?_
    exact ((good_iff.mp (hx (c x))).mp (Or.inr (hlt.trans h))) (hc _)
  exact (ho _ _ hne).resolve_right fun h =>
    ((good_iff.mp (hy (c y))).mp (Or.inl (h.trans ha))) (hc _)

omit [Fintype I] [DecidableEq I] in
private lemma transfer {c : V → I} {r : I → V}
    (hc : ∀ i, c (r i) = i) (ho : ∀ i j, i ≠ j → r i < r j ∨ r j < r i)
    {x y : V} (hx : ∀ i, x ∉ bad c (r i)) (hy : ∀ i, y ∉ bad c (r i))
    (hxy : (x < y ∨ y < x) ↔ c x ≠ c y) :
    x < y ↔ toLinearExtension (r (c x)) < toLinearExtension (r (c y)) := by
  refine ⟨fun h => lin_lt (transfer_lt hc ho hx hy (hxy.mp (Or.inl h)) h), fun h => ?_⟩
  have hne : c x ≠ c y := fun he => h.ne (by rw [he])
  exact (hxy.mpr hne).resolve_right fun hyx =>
    h.not_ge (lin_lt (transfer_lt hc ho hy hx hne.symm hyx)).le

omit [Fintype I] [DecidableEq I] in
private lemma count (c : V → I) (r : I → V) (hc : ∀ i, c (r i) = i)
    (ho : ∀ i j, i ≠ j → r i < r j ∨ r j < r i)
    (U : Finset V) (hu : ∀ x ∉ U, ∀ i, x ∉ bad c (r i)) :
    mismatch (· < ·) (fun x y => toLinearExtension (r (c x)) < toLinearExtension (r (c y))) ≤
      mismatch (compGraph V).Adj (fun x y => c x ≠ c y) + 2 * U.card * Fintype.card V := by
  let E := differences (compGraph V).Adj (fun x y => c x ≠ c y)
  suffices h : differences (· < ·) (fun x y => toLinearExtension (r (c x)) <
      toLinearExtension (r (c y))) ⊆ E ∪ (U ×ˢ univ ∪ univ ×ˢ U) by
    refine (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    apply le_trans (card_union_le _ _)
    rw [card_product, card_product, card_univ]
    exact le_of_eq (by ring)
  rintro ⟨x,y⟩ h
  by_cases hx : x ∈ U
  · simp [hx]
  by_cases hy : y ∈ U
  · simp [hy]
  exact mem_union_left _ (mem_differences.mpr fun hxy =>
    mem_differences.mp h (transfer hc ho (hu x hx) (hu y hy) hxy))

end Orientation
open Orientation

/-- Order a near-complete multipartite comparability graph by its layers.
Exceptional pairs either have an original graph error, or contain an endpoint
which has an error with a chosen layer representative. -/
theorem orient_layers [Fintype I] [DecidableEq I] (c : V → I) {a δ : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hsmall : 4 * Fintype.card I * δ < a^2)
    (hsize : ∀ i, a * Fintype.card V ≤ (#{x | c x = i} : ℝ))
    (hedit : (mismatch (compGraph V).Adj (fun x y => c x ≠ c y) : ℝ) ≤
      δ * (Fintype.card V : ℝ)^2) :
    ∃ o : LinearOrder I, (mismatch (· < ·) (fun x y => o.lt (c x) (c y)) : ℝ) ≤
      (1 + 4 * Fintype.card I / a) * δ * (Fintype.card V : ℝ)^2 := by
  cases isEmpty_or_nonempty V with
  | inl hempty =>
    refine ⟨LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective, ?_⟩
    simp [mismatch, differences]
  | inr hne =>
    let B : ℝ := 2 * δ * Fintype.card V / a
    have hn : 0 < (Fintype.card V : ℝ) := by positivity
    have hb : 0 ≤ B := by unfold B; positivity
    have hs : Fintype.card I * B < a * Fintype.card V / 2 := by
      unfold B
      field_simp
      linarith
    obtain ⟨r,hc,hr,ho⟩ := representatives c univ hb (markov c ha hδ hn hedit) hs hsize
    simp only [mem_univ, forall_const] at hc ho
    let U := univ.biUnion (fun i => bad c (r i))
    have hu (x) (hx : x ∉ U) (i) : x ∉ bad c (r i) :=
      fun h => hx (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
    have hi : Function.Injective (fun i => toLinearExtension (r i)) :=
      fun i j he => (hc i).symm.trans ((congrArg c he).trans (hc j))
    refine ⟨LinearOrder.lift' _ hi, ?_⟩
    have hh := Nat.cast_le (α := ℝ) |>.mpr (Orientation.count c r hc ho U hu)
    push_cast at hh
    refine hh.trans ((add_le_add hedit (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (union_bound c r univ hb hr)
        (show (0:ℝ) ≤ 2 by norm_num)) hn.le)).trans_eq ?_)
    unfold B
    ring

end
end KiwiLean.P6a
