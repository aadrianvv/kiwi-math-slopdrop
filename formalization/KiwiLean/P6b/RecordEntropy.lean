import KiwiLean.P6b.BoxEntropy
import KiwiLean.P6b.ThresholdRecords

/-! Apply the quadratic log gap to the actual rounded threshold records.
A mask removes at most its own cardinality from each color class. -/
namespace KiwiLean.P6b.Box
open Finset KiwiLean.P6a Real
open scoped Classical
noncomputable section

variable {V I : Type}

abbrev Code (V I : Type) [Fintype V] :=
  (I → Fin (Fintype.card V + 1)) × Finset V

def level (V : Type) [Fintype V] (b : I → Fin (Fintype.card V + 1)) (i : I) : ℝ :=
  ((b i).val : ℝ) / Fintype.card V

variable [Fintype V] [DecidableEq V]

def side (c : V → I) (p : Code V I) (x : V) : ℝ :=
  if x ∈ p.2 then 1 else level V p.1 (c x)

theorem side_nonneg (c : V → I) (p : Code V I) (x : V) : 0 ≤ side c p x := by
  unfold side level
  split <;> positivity

variable [Nonempty V]

omit [DecidableEq V] in
theorem level_le_one (b : I → Fin (Fintype.card V + 1)) (i : I) :
    level V b i ≤ 1 := by
  rw [level,div_le_one (by positivity)]
  exact_mod_cast Nat.le_of_lt_succ (b i).isLt

theorem side_le_one (c : V → I) (p : Code V I) (x : V) : side c p x ≤ 1 := by
  unfold side
  split
  · exact le_rfl
  · exact level_le_one p.1 _

variable [Fintype I] [DecidableEq I]

theorem record_volume (c : V → I) {L : ℕ} {p : Code V I}
    (hp : p ∈ thresholdRecords V I L)
    {v : I → ℝ} (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1)
    {γ τ : ℝ} (ht : τ ≤ 1/2) (hγ : ∀ i, 2 * γ ≤ τ * v i)
    (hc : ∀ i, v i - γ ≤ partMass c i)
    (hL : (L:ℝ) ≤ γ * Fintype.card V) (hk : (Fintype.card I:ℝ) ≤ τ * Fintype.card V) :
    (∏ x, side c p x) ≤ exp ((Fintype.card V:ℝ) *
      ((∑ i, v i * log (v i)) + τ * (2 - ∑ i, v i * log (v i)) -
        (∑ i, (level V p.1 i - v i)^2)/16)) := by
  let S := (univ : Finset V) \ p.2
  let m := fun i ↦ (S.filter (fun x ↦ c x = i)).card
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  obtain ⟨hb,hR⟩ := mem_product.mp hp
  have hz : (∑ i, level V p.1 i) ≤ 1 + τ := by
    have hsum : (∑ i, (p.1 i).val) ≤ Fintype.card V + Fintype.card I :=
      (mem_filter.mp hb).2
    have hsum' : ((∑ i, (p.1 i).val : ℕ):ℝ) ≤
        (Fintype.card V:ℝ) + Fintype.card I := by exact_mod_cast hsum
    simp only [level,div_eq_mul_inv,← sum_mul,← Nat.cast_sum]
    rw [← div_eq_mul_inv,div_le_iff₀ hn]
    linarith
  have hm (i : I) : (Fintype.card V:ℝ)*(1-τ)*v i ≤ m i := by
    have hsize : (v i - γ) * Fintype.card V ≤ (colorPart c i).card :=
      (le_div_iff₀ hn).mp (hc i)
    have hmask : (p.2.card:ℝ) ≤ L := Nat.cast_le.mpr (mem_filter.mp hR).2
    have he : colorPart c i \ p.2 = S.filter (fun x ↦ c x = i) := by
      ext x
      simp [colorPart,S,and_comm]
    have hcard : (colorPart c i).card ≤ m i + p.2.card := by
      dsimp only [m]
      rw [← he]
      exact card_le_card_sdiff_add_card
    have hcard' : ((colorPart c i).card:ℝ) ≤ (m i:ℝ) + p.2.card := by
      exact_mod_cast hcard
    linarith only [hsize,hmask,hL,hcard',mul_le_mul_of_nonneg_right (hγ i) hn.le]
  have hmass : ∑ i, m i ≤ Fintype.card V := by
    have h : S.card = ∑ i, m i :=
      card_eq_sum_card_fiberwise (f := c) (t := univ) (s := S) (fun _ _ ↦ mem_univ _)
    exact h.ge.trans (card_le_univ S)
  have he : (∏ x, side c p x) = ∏ i, level V p.1 i ^ m i := by
    calc
      _ = ∏ x ∈ S, side c p x := by
        refine (prod_subset (subset_univ _) ?_).symm
        intro x _ hx
        have h : x ∈ p.2 := by simpa [S] using hx
        exact ite_eq_left h
      _ = ∏ x ∈ S, level V p.1 (c x) := prod_congr rfl fun _ hx ↦
        ite_eq_right (mem_sdiff.mp hx).2
      _ = _ := by
        simpa only [m,prod_const] using (Finset.prod_fiberwise' S c (level V p.1)).symm
  rw [he]
  exact volume Fintype.card_pos hv hs (by intro i; unfold level; positivity) hz ht hm hmass

#print axioms record_volume
end
end KiwiLean.P6b.Box
