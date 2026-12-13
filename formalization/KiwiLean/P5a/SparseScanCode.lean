module

public import KiwiLean.P5a.SparseScanResidual
public import KiwiLean.P5a.PolicyCodeSigned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed coding of sparse mark records

The predictors are supplied by the rounded densities.  One list of signed
integers contains the skip counts followed by the kept-count residuals.
-/

@[expose] public section
namespace KiwiLean.P5a.SparseScan
open Finset DenseDecode Real

def signed (q : ℕ → ℤ) (l : List (ℕ × ℕ)) : List ℤ :=
  ((List.range l.length).map fun i => ((entry l i).1 : ℤ)) ++
    ((List.range l.length).map fun i => ((entry l i).2 : ℤ) - q i)

def code (q : ℕ → ℤ) (l : List (ℕ × ℕ)) : List Bool :=
  PolicyCode.encodeSigned (signed q l)

variable {q q' : ℕ → ℤ} {l l' : List (ℕ × ℕ)}

theorem signed_length : (signed q l).length = 2 * l.length := by simp [signed, two_mul]

theorem recover (h : code q l = code q' l') (hq : ∀ i < l.length, q i = q' i) : l = l' := by
  have he := PolicyCode.encodeSigned_injective h
  have hlen := congrArg List.length he
  rw [signed_length, signed_length] at hlen
  have hll : l.length = l'.length := by omega
  obtain ⟨hu, hv⟩ := List.append_inj he (by simp [hll])
  apply List.ext_getElem hll
  intro i hi hi'
  have hu' := congrArg (fun z : List ℤ => z[i]?) hu
  have hv' := congrArg (fun z : List ℤ => z[i]?) hv
  simp [entry, hi, hi', hq i hi] at hu' hv'
  exact Prod.ext hu' hv'

theorem code_injective (q : ℕ → ℤ) : Function.Injective (code q) :=
  fun _ _ h => recover h (fun _ _ => rfl)

theorem signed_sum :
    (((signed q l).map Int.natAbs).sum : ℝ) = ∑ i ∈ range l.length, residual q l i := by
  rw [signed, List.map_append, List.sum_append, List.map_map, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [residual]

theorem code_length_of_sum {A : ℝ} (hA : 0 ≤ A)
    (h : (∑ i ∈ range l.length, residual q l i) ≤ l.length * A) :
    ((code q l).length : ℝ) ≤ 10 * l.length * (1 + log (1 + A / 2)) := by
  have h₁ := PolicyCode.encodeSigned_length_of_sum_le (signed q l)
    (div_nonneg hA (show (0:ℝ) ≤ 2 by norm_num)) (by
    rw [signed_sum, signed_length, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h])
  rw [signed_length, Nat.cast_mul, Nat.cast_ofNat] at h₁
  exact h₁.trans_eq (by ring)

/-- The code length depends on the normalized comparison errors through
their mean, with the spacing factor absorbed using `1 ≤ c`. -/
theorem code_length_of_errors {P : ℕ → ℕ → ℝ} {w D Dbar : ℕ → ℝ} {a b u : ℕ → ℕ}
    {M : ℕ} {c r R A : ℝ} (v : Valid P (fun i => c * r * w i) a b M)
    (hc : 1 ≤ c) (hr : 0 < r) (hR : 0 ≤ R) (hw : ∀ i < M, 0 < w i)
    (hratio : ∀ i, i+1 < M → w i ≤ 2 * w (i+1))
    (hD : ∀ i < M, |D i - Dbar i| ≤ R)
    (hu : ∀ i < M, stop P (fun i => c * r * w i) a b i ≤ u i)
    (hua : ∀ i < M, u i ≤ a i) (hA : 0 ≤ A)
    (hE : (∑ i ∈ range M, (keepError P w D a b i +
      skipError P w (ptr P (fun i => c * r * w i) b) u i)) ≤ M * A) :
    ((code (predict (c*r) Dbar) (records P (fun i => c * r * w i) a b M)).length : ℝ) ≤
      10 * M * (1 + log (1 + (7 + (R + A) / r) / 2)) := by
  have h := residual_total v hc hr hR hw hratio hD hu hua
  have hsum := h.trans (add_le_add_right (div_le_div_of_nonneg_right hE hr.le) _)
  have hlen := code_length_of_sum (q := predict (c*r) Dbar)
    (l := records P (fun i => c * r * w i) a b M)
    (show 0 ≤ 7 + (R + A) / r from add_nonneg (by norm_num) (div_nonneg (add_nonneg hR hA) hr.le))
    (by rw [records_length]; exact hsum.trans_eq (by ring))
  rwa [records_length] at hlen

end KiwiLean.P5a.SparseScan
