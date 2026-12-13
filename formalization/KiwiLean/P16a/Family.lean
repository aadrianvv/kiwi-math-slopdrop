module

public import KiwiLean.P16a.Collection
public import KiwiLean.P16a.PrimesScale
public import KiwiLean.P16a.ThinBounds

/-! Extracting a polynomial number of short bicycles with hereditary surplus. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Bicycle

private lemma collection_length {v n s : ℕ} {e w : ℝ} (hs : 0 < s) (hv : 2*v ≤ n)
    (he : s+v ≤ s * ⌊(n:ℝ)^e⌋₊) (hn : Thin.Large 0 (w-e) n) :
    16 * (1 + (v:ℝ)/s) * Real.log (2*v) ≤ (n:ℝ)^w := by
  have hn' := hn.pos
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hr : 1 + (v:ℝ)/s ≤ (n:ℝ)^e := by
    have hh : (s:ℝ) + v ≤ (s:ℝ) * ⌊(n:ℝ)^e⌋₊ := by exact_mod_cast he
    refine le_trans ?_ (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) e))
    rw [← le_sub_iff_add_le', div_le_iff₀ hs']
    linarith only [hh]
  have hl : 16 * Real.log (2*v) ≤ (n:ℝ)^(w-e) := by
    rcases Nat.eq_zero_or_pos v with rfl | hv'
    · simpa using (Real.rpow_nonneg (Nat.cast_nonneg n) (w-e))
    have hh := Real.log_le_log (by positivity : 0 < 2*(v:ℝ))
      (show 2*(v:ℝ) ≤ n by exact_mod_cast hv)
    have hlog := hn.log
    norm_num at hlog
    linarith only [hh,hlog,Real.log_nonneg hn.one]
  rw [mul_right_comm]
  exact (mul_le_mul hl hr (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq
    (by rw [← Real.rpow_add hn', sub_add_cancel])

/-- In a graph with 2s units of excess and at most 2√n + 2s vertices, one
may extract s bicycles, each using at most n^w labels. Any subcollection
retains a surplus at least as large as its cardinality. -/
theorem short_collection {s : ℕ → ℕ} {a w : ℝ} (hs : Growth s a) (ha : a ≤ 1/2)
    (hw : 1/2 < a+w) :
    ∀ᶠ n in atTop, ∀ (A : Finset ℕ) (x y : ℕ → ℕ),
      (vertices x y A).card ≤ 2*n.sqrt + 2*s n →
      (vertices x y A).card + 2*s n ≤ A.card →
      ∃ C : Finset (Finset ℕ), C.card = s n ∧ Collection x y A C ((n:ℝ)^w) := by
  obtain ⟨e,he,he'⟩ := exists_between (show 1/2 - a < w by linarith)
  have he₀ : 0 < e := by linarith
  have htwo := Growth.const (by decide : 0 < 2)
  have hV := (htwo.mul Growth.natSqrt).add (htwo.mul hs)
  rw [zero_add, zero_add, max_eq_left ha] at hV
  have h₁ := (htwo.mul hV).lt Growth.id (by norm_num)
  have h₂ := (hs.add hV).lt (hs.mul (Growth.floor he₀)) (by rw [max_eq_right ha]; linarith)
  filter_upwards [hs.pos,h₁,h₂,Thin.eventually_large 0 (sub_pos.mpr he')]
    with n hn hv he'' hlog A x y hsize hex
  obtain ⟨C,hcard,hC⟩ := collect_bicycles x y A hn le_rfl (s n) (by omega)
  refine ⟨C,hcard,hC.sub,hC.minimal,?_,hC.surplus⟩
  intro B hB
  exact (hC.size B hB).trans (collection_length hn (by omega) (by omega) hlog)

end KiwiLean.P16a
