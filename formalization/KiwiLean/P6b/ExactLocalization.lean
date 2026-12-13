import KiwiLean.P6b.ExactInterior
import KiwiLean.P6b.ExactPivotCore

/-! Uniform localization for all fixed 0 < p ≤ 1/2. This theorem
applies simultaneously to the two polar extremal problems and does
not assume that the given graph itself is a comparability graph. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.Reciprocal Filter
open scoped Classical
noncomputable section

theorem localizes_of_profile {H : ℝ → ℝ} {p : ℝ} (h : Scalar.Profile H)
    (hp : 0 < p) (hp' : p ≤ 1/2) :
    ∃ α > 0, ∃ K : ℕ, Stable p ⌈1/p⌉₊ α K := by
  let k := ⌈1/p⌉₊
  have hlo : (2:ℝ) ≤ 1/p := (le_div_iff₀ hp).mpr (by linarith only [hp'])
  have hk : 2 ≤ k := by
    have hh : (2:ℝ) ≤ k := hlo.trans (Nat.le_ceil _)
    exact_mod_cast hh
  let t := k-1
  have htk : k = t+1 := by unfold t; omega
  have ht : 1 ≤ t := by omega
  have ht₀ : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hs : (k:ℝ) = t+1 := by exact_mod_cast htk
  have hl : pivot t ≤ p := by
    have h₁ : 1/p ≤ (k:ℝ) := Nat.le_ceil _
    rw [hs] at h₁
    rw [pivot,div_le_iff₀ (by positivity)]
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp h₁
  change ∃ α > 0, ∃ K : ℕ, Stable p k α K
  rw [htk]
  rcases hl.eq_or_lt with he|hl'
  · rw [← he]
    exact ⟨_,half_pos (pivot_pos t),0,stable_reciprocal h ht⟩
  have ht' : 2 ≤ t := by
    by_contra! hbad
    have he : t = 1 := by omega
    rw [he,pivot] at hl'
    norm_num at hl'
    linarith only [hl',hp']
  have hu : p < 1/(t:ℝ) := by
    have h₁ : (k:ℝ) < 1/p+1 := Nat.ceil_lt_add_one (by positivity)
    have h₂ : (t:ℝ) < 1/p := by linarith only [h₁,hs]
    rw [lt_div_iff₀ ht₀,mul_comm]
    exact (lt_div_iff₀ hp).mp h₂
  exact ⟨_,half_pos (mass_equations ht hl' hu).1,_,stable_interior h ht' hl' hu⟩

theorem localizes {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) :
    ∃ α > 0, ∃ K : ℕ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = n → density G ≤ cap p n →
        cap p n*(n:ℝ)^2 ≤ density G*(n:ℝ)^2+2 →
        ((fPlus n (1-p):ℝ)/n.factorial ≤ gridVolume G ∨ 1 ≤ (fMinus n p:ℝ)*gridVolume G) →
        ∃ c : V → Fin ⌈1/p⌉₊, Localized G c α K ε := by
  obtain ⟨_,h⟩ := Scalar.exists_profile
  exact localizes_of_profile h hp hp'

#print axioms localizes_of_profile
#print axioms localizes
end
end KiwiLean.P6b.Exact
