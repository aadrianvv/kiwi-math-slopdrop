module

public import KiwiLean.P5a.Balance
public import KiwiLean.P5a.IterationDyadic
public import KiwiLean.P5a.LawAverage
public import KiwiLean.P5a.Regime

/-!
# The finite split law for the iteration

A uniformly selected child has an integer number of roots in a finite
interval. We use a single finite law to transfer the mean, second moment,
failure probability and score, with support bounds valid at every atom.
-/

@[expose] public section
namespace KiwiLean.P5a.Query.Regime

open MeasureTheory Real Finset Iteration

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {k m a h j r : ℕ} {D δ ε C s : ℝ} {T : ℕ → ℝ}

/-- The balanced moment bounds and an expected score comparison give a
local law. The score function is arbitrary. -/
theorem localLaw_of_integrals (w : Regime D k m a h δ)
    (hε : 0 < ε) (hδ : δ = ε * D ^ (-1 / 3 : ℝ)) (hD : balanceThreshold C ε ≤ D)
    (hk : D ^ (2 / 5 : ℝ) ≤ k) (hk' : (k : ℝ) < 2 * D ^ (2 / 5 : ℝ))
    (hj : k = 2 ^ j) (hr : a = 2 ^ r)
    (Y : Ω → ℕ → ℕ) (hm : ∀ i, Measurable (fun ω => Y ω i))
    (hb : ∀ ω i, i < k → Y ω i ≤ 2 * m)
    (hs : ∀ ω i, i < k → Y ω i = 0 ∨
      D / 2 ≤ (Y ω i : ℝ) / a ∧ (Y ω i : ℝ) / a ≤ 2 * D)
    (hf : (∫ ω, (∑ i ∈ range k, if Y ω i = 0 then (1 : ℝ) else 0) / (k : ℝ) ∂μ) ≤
      1 / D ^ 20)
    (hmean : ((h : ℝ) * √((k : ℝ) * a * m * δ) / 192 - 10 * k * m / D ^ 10) / (k * a) ≤
      ∫ ω, (∑ i ∈ range k, ((Y ω i : ℝ) / a - D)) / (k : ℝ) ∂μ)
    (hvar : (∫ ω, (∑ i ∈ range k, ((Y ω i : ℝ) / a - D) ^ 2) / (k : ℝ) ∂μ) ≤
      8 * D ^ 2 * δ ^ 2 * h +
      C * (1 + (k : ℝ) ^ 2 + D * (1 + (scanLength h : ℝ)) * (1 + log k) +
        (1 + (scanLength h : ℝ)) ^ 2 + (D ^ 18)⁻¹))
    (hscore : (∫ ω, (∑ i ∈ range k, T (Y ω i)) / (k : ℝ) ∂μ) ≤ s) :
    Nonempty (LocalLaw (√ε / 384) (9 * ε ^ 2) 1000 D s j r T) := by
  have ha : 0 < (a : ℝ) := by exact_mod_cast w.child
  have hh : 1 ≤ (h : ℝ) := by exact_mod_cast w.count
  obtain ⟨hgain, hsq⟩ := split_balance hε hD hk hk' ha w.density hδ hh
    (by positivity) (add_le_add_right w.scan 1) hmean hvar
  obtain ⟨p, roots, hp, hone, hsup, heq⟩ := law_average_roots μ Y hm w.window.pos hb
  have hden (n : ℕ) : Iteration.density r n = (n : ℝ) / a := by
    simp [Iteration.density, hr]
  have hzero (n : ℕ) : Iteration.density r n = 0 ↔ n = 0 := by
    simp [hden, ha.ne']
  have hsupport (l) : Iteration.density r (roots l) = 0 ∨
      D / 2 ≤ Iteration.density r (roots l) ∧ Iteration.density r (roots l) ≤ 2 * D := by
    obtain ⟨ω, i, hi, he⟩ := hsup l
    rw [← he, hzero, hden]
    exact hs ω i hi
  refine ⟨{
    ι := Fin (2 * m + 1)
    p := p
    roots := roots
    rounds := h
    rounds_one := hh
    rounds_log := by simpa [hj] using w.cost
    prob := hp
    total := hone
    support := fun l => (hsupport l).imp_right And.left
    cap := ?_
    mean := ?_
    variance := ?_
    failure := ?_
    score := (heq T).trans_le hscore
  }⟩
  · intro l
    rcases hsupport l with he | h
    · have := (balanceThreshold_ge_one C ε).trans hD
      linarith
    · exact h.2
  · simp_rw [hden]
    rw [heq (fun n => (n : ℝ) / a - D)]
    exact hgain
  · simp_rw [hden]
    rw [heq (fun n => ((n : ℝ) / a - D) ^ 2)]
    exact hsq
  · simp_rw [hzero]
    rw [heq (fun n => if n = 0 then (1 : ℝ) else 0)]
    exact hf

end KiwiLean.P5a.Query.Regime
