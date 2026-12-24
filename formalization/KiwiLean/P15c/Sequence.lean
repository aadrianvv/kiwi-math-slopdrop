module

public import KiwiLean.P15c.DigitsStar
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Adjoining the index coordinate converts an estimate on all prefixes of
a sequence into an estimate in one more dimension (§5). -/
@[expose] public section
namespace KiwiLean.P15c
open Finset
noncomputable section

variable {V : Type} [Fintype V] {d N : ℕ}

/-- The extra coordinate lists the indices in increasing order. -/
def withIndex (P : ℕ → Fin d → ℝ) (e : V ≃ Fin N) (x : V) : Fin (d+1) → ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) (P (e x).val) ((e x).val / (N:ℝ))

private lemma index_sum (e : V ≃ Fin N) (hN : 0 < N) (f : ℕ → ℝ) {a : ℝ} (ha : a ≤ 1) :
    (∑ x : V, f (e x).val * (if (e x).val / (N:ℝ) < a then (1:ℝ) else 0)) =
    ∑ i : Fin ⌈a*N⌉₊, f i.val := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hn : ⌈a*N⌉₊ ≤ N := Nat.ceil_le.mpr (mul_le_of_le_one_left hp.le ha)
  let g (i : ℕ) := f i * (if (i:ℝ) / N < a then 1 else 0)
  rw [Fintype.sum_equiv e _ (fun i ↦ g i.val) (by intro; rfl),
    Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range f]
  have he (i : ℕ) : g i = if i < ⌈a*N⌉₊ then f i else 0 := by
    simp [g, Nat.lt_ceil, div_lt_iff₀ hp]
  simp_rw [he]
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  exact ⟨And.right, fun hi ↦ ⟨hi.trans_le hn, hi⟩⟩

/-- Rounding the last endpoint up to the nearest grid value changes the
expected count by at most one, with no change to the actual prefix. -/
theorem starBound_withIndex (P : ℕ → Fin d → ℝ) (e : V ≃ Fin N)
    (hN : 0 < N) {D : ℝ}
    (h : ∀ n ≤ N, StarBound (fun i : Fin n ↦ P i.val) n D) :
    StarBound (withIndex P e) N (D+1) := by
  intro a ha hb
  let t := a (Fin.last d)
  let u (j : Fin d) := a j.castSucc
  let n := ⌈t*N⌉₊
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have ht : 0 ≤ t*N := mul_nonneg (ha _) hN'.le
  have hn : n ≤ N := Nat.ceil_le.mpr (mul_le_of_le_one_left hN'.le (hb _))
  have hle : t*N ≤ (n:ℝ) := Nat.le_ceil _
  have hlt : (n:ℝ) < t*N + 1 := Nat.ceil_lt_add_one ht
  have h₀ : 0 ≤ ∏ j, u j := prod_nonneg fun j _ ↦ ha _
  have h₁ : ∏ j, u j ≤ 1 := prod_le_one₀ (fun j _ ↦ ha _) (fun j _ ↦ hb _)
  let f (i : ℕ) := ∏ j, if P i j < u j then (1:ℝ) else 0
  have hc : (∑ x : V, ∏ j, if withIndex P e x j < a j then (1:ℝ) else 0) =
      ∑ i : Fin n, f i.val := by
    refine Eq.trans ?_ (index_sum e hN f (hb (Fin.last d)))
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Fin.prod_univ_castSucc]
    simp only [withIndex, Fin.snoc_castSucc, Fin.snoc_last, f, u, t]
  rw [hc, Fin.prod_univ_castSucc]
  change |(∑ i : Fin n, f i.val) - (N:ℝ) * ((∏ j, u j) * t)| ≤ _
  have hh : |(∑ i : Fin n, f i.val) - (n:ℝ) * (∏ j, u j)| ≤ D :=
    h n hn u (fun _ ↦ ha _) (fun _ ↦ hb _)
  have he := mul_le_mul_of_nonneg_right hle h₀
  have he' := mul_le_mul_of_nonneg_right hlt.le h₀
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hh).1, he],
    by linarith only [(abs_le.mp hh).2, he', h₁]⟩

end
end KiwiLean.P15c
