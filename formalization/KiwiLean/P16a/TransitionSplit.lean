module

public import KiwiLean.P16a.QuantileOneFinite

/-! Separate integers with one large prime power from a family with
a common number of distinct prime factors. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Real
open scoped Nat.Prime

namespace TransitionSplit

private lemma small {n t : ℕ} {U : ℝ} (ht : 1 ≤ t) (htn : t ≤ n)
    (hu : U = log ((n:ℝ)/t)) (hexp : exp (-U) ≤ 1/10) :
    (#{x ∈ Icc 1 n | log (x:ℕ) < log n-2*U}:ℝ) ≤ (t:ℝ)/10 := by
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (ht.trans htn)
  rw [log_div hn'.ne' ht'.ne'] at hu
  have he : exp (log n - 2*U) ≤ (t:ℝ)/10 := by
    rw [show log n - 2*U = log t + (-U) by linarith only [hu], exp_add, exp_log ht']
    linarith only [mul_le_mul_of_nonneg_left hexp ht'.le]
  have hsub : (Icc 1 n).filter (fun x => log (x:ℕ) < log n-2*U) ⊆ Icc 1 ⌊(t:ℝ)/10⌋₊ := by
    intro x hx
    obtain ⟨hxn,hl⟩ := mem_filter.mp hx
    have hpos := (mem_Icc.mp hxn).1
    exact mem_Icc.mpr ⟨hpos,Nat.le_floor
      (((log_lt_iff_lt_exp (Nat.cast_pos.mpr hpos)).mp hl).le.trans he)⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))

private lemma group {t : ℕ} {h ε : ℝ} {D : Finset ℕ}
    (hh : 0 < h) (he : 0 < ε) (he' : ε < 1)
    (hd : (t:ℝ)/4 < D.card) (hc : ∀ x ∈ D, (x.primeFactors.card:ℝ) ≤ (1+ε)*h) :
    ∃ r : ℕ, (r:ℝ) ≤ (1+ε)*h ∧
      (t:ℝ)/(4*(2*h+1)) ≤ (#{x ∈ D | x.primeFactors.card = r}:ℝ) := by
  let R := ⌊(1+ε)*h⌋₊
  let a := (t:ℝ)/(4*(2*h+1))
  have ha : 0 ≤ a := by unfold a; positivity
  have hf (x : ℕ) (hx : x ∈ D) : x.primeFactors.card ∈ range (R+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hc x hx)))
  have hb : (R:ℝ) + 1 ≤ 2*h+1 := by
    have hR : (R:ℝ) ≤ (1+ε)*h := Nat.floor_le (by positivity)
    linarith only [hR, mul_le_mul_of_nonneg_right he'.le hh.le]
  have hmul : (range (R+1)).card * ⌊a⌋₊ < D.card := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    refine lt_of_le_of_lt ?_ hd
    refine le_trans (mul_le_mul hb (Nat.floor_le ha) (by positivity) (by positivity)) ?_
    unfold a
    exact le_of_eq (by field_simp)
  obtain ⟨r,hr,hcnt⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hmul
  exact ⟨r,(Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hr))).trans
    (Nat.floor_le (by positivity)), ((Nat.floor_lt ha).mp hcnt).le⟩

end TransitionSplit

/-- After removing the two exceptional sets, either the large-prime-power
family retains an excess or a single exact support size occurs often enough. -/
theorem transition_split {n t : ℕ} {U h ε : ℝ} {A : Finset ℕ}
    (ht : 1 ≤ t) (htn : t ≤ n) (hu : U = log ((n:ℝ)/t)) (_hu' : 1 < U)
    (hh : 0 < h) (he : 0 < ε) (he' : ε < 1) (hA : A ⊆ Icc 1 n) (ha : A.card = π n+t)
    (htail : (#{x ∈ Icc 1 n | (1+ε)*h < (x.primeFactors.card:ℝ)}:ℝ) ≤ (t:ℝ)/10)
    (hexp : exp (-U) ≤ 1/10) :
    ∃ B ⊆ A, (((π n:ℝ)+(t:ℝ)/4 ≤ B.card ∧ ∀ x ∈ B,
      x.primeFactors.card ≤ ⌊(1+ε)*h⌋₊ ∧
      ∃ p ∈ x.primeFactors, (3/4:ℝ)*log n < log (p^(x.factorization p):ℕ)) ∨
      ∃ r : ℕ, (r:ℝ) ≤ (1+ε)*h ∧ (t:ℝ)/(4*(2*h+1)) ≤ B.card ∧
        ∀ x ∈ B, x.primeFactors.card = r ∧ log n-2*U ≤ log (x:ℕ) ∧
          ∀ p ∈ x.primeFactors, log (p^(x.factorization p):ℕ) ≤ 3*log n/4) := by
  let T := (Icc 1 n).filter fun x => (1+ε)*h < (x.primeFactors.card:ℝ)
  let X := (Icc 1 n).filter fun x => log (x:ℕ) < log n-2*U
  let B := A.filter fun x => x.primeFactors.card ≤ ⌊(1+ε)*h⌋₊ ∧
    ∃ p ∈ x.primeFactors, (3/4:ℝ)*log n < log (p^(x.factorization p):ℕ)
  let D := A.filter fun x => (x.primeFactors.card:ℝ) ≤ (1+ε)*h ∧ log n-2*U ≤ log (x:ℕ) ∧
    ∀ p ∈ x.primeFactors, log (p^(x.factorization p):ℕ) ≤ 3*log n/4
  rcases le_or_gt ((π n:ℝ)+(t:ℝ)/4) (B.card:ℝ) with hb | hb
  · exact ⟨B,filter_subset _ _,.inl ⟨hb,fun _ hx => (mem_filter.mp hx).2⟩⟩
  have hsub : A ⊆ (T ∪ X) ∪ (B ∪ D) := by
    intro x hx
    rcases lt_or_ge ((1+ε)*h) (x.primeFactors.card:ℝ) with hc | hc
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hA hx,hc⟩))
    rcases lt_or_ge (log (x:ℕ)) (log n-2*U) with hl | hl
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hA hx,hl⟩))
    refine mem_union_right _ ?_
    by_cases hp : ∃ p ∈ x.primeFactors, (3/4:ℝ)*log n < log (p^(x.factorization p):ℕ)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,Nat.le_floor hc,hp⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨hx,hc,hl,fun p hpx => ?_⟩)
    exact le_of_not_gt fun h' => hp ⟨p,hpx,by linarith only [h']⟩
  have hsum : A.card ≤ T.card + X.card + (B.card + D.card) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  rw [ha] at hsum
  have hsum' := Nat.cast_le (α := ℝ) |>.mpr hsum
  push_cast at hsum'
  change (T.card:ℝ) ≤ (t:ℝ)/10 at htail
  have hx : (X.card:ℝ) ≤ (t:ℝ)/10 := TransitionSplit.small ht htn hu hexp
  have hd : (t:ℝ)/4 < D.card := by
    linarith only [hsum',htail,hx,hb,Nat.cast_nonneg (α := ℝ) t]
  obtain ⟨r,hr,hcnt⟩ := TransitionSplit.group hh he he' hd fun _ hy => (mem_filter.mp hy).2.1
  refine ⟨D.filter fun x => x.primeFactors.card = r, (filter_subset _ _).trans (filter_subset _ _),
    .inr ⟨r,hr,hcnt,?_⟩⟩
  intro x hy
  obtain ⟨hxd,hxr⟩ := mem_filter.mp hy
  exact ⟨hxr,(mem_filter.mp hxd).2.2⟩

end KiwiLean.P16a
