module

public import KiwiLean.P16a.DenseOne
public import KiwiLean.P16a.DenseMany
public import KiwiLean.P16a.DenseTail

/-! Combine the two support constructions after discarding the two exceptional tails. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real Asymptotics
open scoped Nat.Prime

private lemma extend_witness {A B : Finset ℕ} {R : ℕ} (hB : B ⊆ A) (h : Witness B R) :
    Witness A R := by
  obtain ⟨P,hP,hpr,hs⟩ := h
  exact ⟨P,hP,hpr,hs.trans_le (card_le_card (supported_mono hB Subset.rfl))⟩

/-- At least one of the two regimes has enough members. Only the regime
with at most one large prime needs an excess over the prime count. -/
theorem dense_split {t : ℕ → ℕ} (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ t n ≤ n)
    (hj : (fun n : ℕ => log (log n)) =o[atTop] (fun n => log ((n:ℝ)/t n)))
    (hu : (fun n : ℕ => log ((n:ℝ)/t n)) =o[atTop] (fun n => √(log n * log (log n))))
    {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, let U := log ((n:ℝ)/t n)
      let J := log (log n)
      ∀ R : ℕ, (1+2*ε)*4*U/log U ≤ (R:ℝ) → (R:ℝ) ≤ 10*U →
        (1+ε)*U/log (U/J) + s + (R:ℝ)/s + 1 ≤ R → f (π n+t n) n ≤ R := by
  have hs' : 0 < s := by omega
  have hC : 0 < 10*(s:ℝ) := by positivity
  filter_upwards [dense_tail he hC ht hj, dense_one ht hj hu hC he, dense_many ht hj hs]
    with n htail hone hmany U J R hlo hhi hfit
  apply f_le
  intro A hA ha
  let Y := exp (10*(s:ℝ)*U)
  let large (x : ℕ) := (x.primeFactors.filter (fun p : ℕ => Y < (p:ℝ))).card
  let small (x : ℕ) := (x.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ Y)).card
  let r := (1+ε)*U/log (U/J)
  let h := (1+ε)*U/log U
  let X := (Icc 1 n).filter fun x => r < (x.primeFactors.card:ℝ)
  let Z := (Icc 1 n).filter fun x => h < (small x:ℝ)
  let B := A.filter fun x => (small x:ℝ) ≤ h ∧ large x ≤ 1
  let D := A.filter fun x => (x.primeFactors.card:ℝ) ≤ r ∧ 2 ≤ large x
  have hB : B ⊆ A := filter_subset _ _
  have hD : D ⊆ A := filter_subset _ _
  rcases le_or_gt ((π n:ℝ)+(t n:ℝ)/4) (B.card:ℝ) with hb | hb
  · exact extend_witness hB (hone R hlo hhi B (hB.trans hA) hb fun x hx => (mem_filter.mp hx).2)
  have hd : (t n:ℝ)/4 ≤ D.card := by
    have hsub : A ⊆ (X ∪ Z) ∪ (B ∪ D) := by
      intro x hx
      rcases lt_or_ge r (x.primeFactors.card:ℝ) with hr | hr
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hA hx,hr⟩))
      rcases lt_or_ge h (small x:ℝ) with hh | hh
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hA hx,hh⟩))
      refine mem_union_right _ ?_
      rcases le_or_gt (large x) 1 with hl | hl
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,hh,hl⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,hr,hl⟩)
    have hsum : A.card ≤ X.card + Z.card + (B.card + D.card) :=
      (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
    rw [ha] at hsum
    have hsum' := Nat.cast_le (α := ℝ) |>.mpr hsum
    push_cast at hsum'
    change (X.card:ℝ) ≤ (t n:ℝ)/10 ∧ (Z.card:ℝ) ≤ (t n:ℝ)/10 at htail
    linarith only [hsum',htail.1,htail.2,hb,Nat.cast_nonneg (α := ℝ) (t n)]
  refine extend_witness hD (hmany R hhi D (hD.trans hA) hd
    (fun _ hx => (mem_filter.mp hx).2.2) ?_)
  intro x hx
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  exact le_trans (add_le_add_left (add_le_add (add_le_add_left (mem_filter.mp hx).2.1 _)
    Nat.cast_div_le) _) hfit

end KiwiLean.P16a
