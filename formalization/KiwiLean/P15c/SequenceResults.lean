import KiwiLean.P15c.SequenceDigits
import KiwiLean.P15c.AppendQuality
import KiwiLean.P15c.PrefixRate
import KiwiLean.P15c.Net

/-! Infinitely many large prefixes of a digital sequence, §5. -/

namespace KiwiLean.P15c
open Filter Finset

variable {F : Type} [Field F] [Fintype F] {d q : ℕ}
    {C : Fin d → ℕ → ℕ → F} {σ : (Fin d × ℕ) → F ≃ Fin q} {τ : ℕ → F ≃ Fin q}
    {P : ℕ → Fin d → ℝ} {D : ℕ → ℝ}

/-- Choose a positive prefix maximizing the supplied discrepancy bounds.
The empty prefix has zero discrepancy. This gives a common bound for
every prefix, allowing the last coordinate to record the input index. -/
private theorem prefix_net [NeZero q] (hseq : SequenceDigits C σ τ P)
    (hp : ∀ i j, P i j < 1)
    (star : ∀ n : ℕ, StarBound (fun i : Fin n => P i.val) n (D n))
    (m : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ q^m ∧
      StarBound (digitalPoint m (appendedForms C m) (appendedDigits σ τ m))
        ((q:ℝ)^m) (((d:ℝ)+2) * (D n + 1)) := by
  have hnq : 1 ≤ q^m := pow_pos (NeZero.pos q) _
  obtain ⟨n, hn, hmax⟩ := exists_max_image (Icc 1 (q^m)) D
    ⟨1, mem_Icc.mpr ⟨le_rfl, hnq⟩⟩
  have hD : 0 ≤ D n :=
    (abs_nonneg _).trans (star n (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one))
  have hs : ∀ k ≤ q^m, StarBound (fun i : Fin k => P i.val) k (D n) := by
    intro k hk a ha hb
    rcases k with _ | k
    · simpa using hD
    exact (star _ a ha hb).trans (hmax _ (mem_Icc.mpr ⟨Nat.succ_pos _, hk⟩))
  have ht := sequence_transfer C σ τ hseq hp m hs
  refine ⟨n, (mem_Icc.mp hn).1, (mem_Icc.mp hn).2, fun a ha hb => (ht a ha hb).trans ?_⟩
  push_cast
  linarith only [hD, mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hD]

/-- Uniform factor for sequences of quality at most t. -/
noncomputable def sequenceConst (q d t : ℕ) : ℝ :=
  (q:ℝ)^d * (2 * (netConst (d+1) * ((d:ℝ)+2) * (((t:ℝ)+1)^2)^d))

/-- Uniform factor for arbitrary generating matrices. -/
noncomputable def sequenceLogConst (q d : ℕ) : ℝ :=
  (4*q:ℝ)^d * (2 * (logConst (d+1) q * ((d:ℝ)+2)))

theorem sequenceConst_pos (hq : 2 ≤ q) (d t : ℕ) : 0 < sequenceConst q d t := by
  have := netConst_pos (d+1)
  have : 0 < q := by omega
  unfold sequenceConst
  positivity

theorem sequenceLogConst_pos (hq : 2 ≤ q) (d : ℕ) : 0 < sequenceLogConst q d := by
  have := logConst_pos (d+1) q
  have : 0 < q := by omega
  unfold sequenceLogConst
  positivity

/-- Every sequence with bounded quality has the full logarithmic power
along infinitely many prefixes, including under fixed digit relabelings. -/
theorem sequence_bounded {t : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d) (hf : Fintype.card F = q)
    (hseq : SequenceDigits C σ τ P) (hp : ∀ i j, P i j < 1)
    (star : ∀ n : ℕ, StarBound (fun i : Fin n => P i.val) n (D n))
    (hc : ∀ n : ℕ, PrefixIndependent F (seqForms C n) n t) :
    ∃ᶠ n : ℕ in atTop, (Real.log n)^d ≤ sequenceConst q d t * D n := by
  let : NeZero q := ⟨by omega⟩
  have hconst := netConst_pos (d+1)
  refine prefix_rate (C := netConst (d+1) * ((d:ℝ)+2) * (((t:ℝ)+1)^2)^d)
    hq hd (by positivity) ?_
  intro m _
  obtain ⟨n, hn, hnq, hs⟩ := prefix_net hseq hp star m
  have hv : Fintype.card (Fin m → F) = q^m := by simp [hf]
  have hb := net_bounded (by omega : 3 ≤ d+1) hq hf hv (appended_quality C hc m) hs
  rw [Nat.add_sub_cancel, div_pow, div_le_iff₀ (by positivity)] at hb
  exact ⟨n, hn, hnq, hb.trans_eq (by ring)⟩

/-- Without a quality hypothesis the same argument gives the lower rate
with a power of log log n lost. -/
theorem sequence_general (hq : 2 ≤ q) (hd : 2 ≤ d) (hf : Fintype.card F = q)
    (hseq : SequenceDigits C σ τ P) (hp : ∀ i j, P i j < 1)
    (star : ∀ n : ℕ, StarBound (fun i : Fin n => P i.val) n (D n)) :
    ∃ᶠ n : ℕ in atTop,
      (Real.log n / (Real.log (Real.log n))^2)^d ≤ sequenceLogConst q d * D n := by
  let : NeZero q := ⟨by omega⟩
  have hconst := logConst_pos (d+1) q
  refine prefix_log_rate (C := logConst (d+1) q * ((d:ℝ)+2)) hq hd (by positivity) ?_
  intro m hm
  obtain ⟨n, hn, hnq, hs⟩ := prefix_net hseq hp star m
  have hv : Fintype.card (Fin m → F) = q^m := by simp [hf]
  have hb := net_general (by omega : 3 ≤ d+1) hq hf hv hm hs
  rw [Nat.add_sub_cancel, ← mul_assoc] at hb
  exact ⟨n, hn, hnq, hb⟩

end KiwiLean.P15c
