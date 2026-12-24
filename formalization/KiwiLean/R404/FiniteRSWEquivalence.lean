import KiwiLean.R404.StrictBoardLines
import KiwiLean.R404.InnerBoardGluing
import KiwiLean.R404.Dec24NolinRSWSourceReduction

/-! A tail criterion for both finite RSW estimates on the actual site law.
The cutoff can depend on the input probability. It must work at all biases. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set MeasureTheory Aspect

def coreProb (p : Bias) (w h : ℕ) := (siteLaw p).real (core 0 0 w h)

theorem coreProb_eq (p : Bias) {w : ℕ} (hw : 2 ≤ w) (h : ℕ) :
    coreProb p w h = (siteLaw p).real (relaxedHorizontal 0 0 w h) := by
  rw [coreProb, core_eq hw]

/-- At height n the colored board has horizontal span n−2. Increase that span
by its integer fifteenth, and allow arbitrary input-dependent finite exceptions. -/
structure NarrowTail : Prop where
  positive : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ q : ℝ, 0 < q ∧ ∃ N : ℕ,
    ∀ p n, N ≤ n → 17 ≤ n → δ ≤ coreProb p n n → q ≤ coreProb p (increment n) n
  at_one : ∀ δ : ℝ, 0 < δ → ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧ ∃ N : ℕ,
    ∀ p n, N ≤ n → 17 ≤ n → 1-e ≤ coreProb p n n → 1-δ ≤ coreProb p (increment n) n

theorem finite_rsw_of_narrow (H : NarrowTail) : FiniteBernoulliRSW := by
  have L : Lines coreProb (fun p => (p : ℝ)) := siteLaw_lines
  have G : InnerGluing coreProb := core_inner_gluing
  constructor
  · intro k hk δ hd hu
    obtain ⟨q,hq,step⟩ := positive_of_tail L G H.positive k hk δ hd hu
    refine ⟨q,hq,?_⟩
    intro p n hn
    have big : 2 ≤ k*n := by nlinarith
    rw [← coreProb_eq p hn, ← coreProb_eq p big]
    exact step p n hn
  · intro k hk δ hd
    obtain ⟨e,he,eh,step⟩ := at_one_of_tail L G H.at_one k hk δ hd
    refine ⟨e,he,eh,?_⟩
    intro p n hn
    have big : 2 ≤ k*n := by nlinarith
    rw [← coreProb_eq p hn, ← coreProb_eq p big]
    exact step p n hn

theorem narrow_iff_finite_rsw : NarrowTail ↔ FiniteBernoulliRSW := by
  refine ⟨finite_rsw_of_narrow, fun H => ?_⟩
  have cut (p : Bias) (n : ℕ) (hn : 17 ≤ n) :
      (siteLaw p).real (relaxedHorizontal 0 0 (2*n) n) ≤ coreProb p (increment n) n := by
    rw [← coreProb_eq p (by omega : 2 ≤ 2*n)]
    exact core_inner_gluing.cut p n (increment n) (2*n) (by omega)
      (by unfold increment; omega) (by unfold increment; omega)
  constructor
  · intro δ hd hu
    obtain ⟨q,hq,step⟩ := H.positive 2 le_rfl δ hd hu
    refine ⟨q,hq,17,?_⟩
    intro p n _ hn h
    rw [coreProb_eq p (by omega : 2 ≤ n)] at h
    exact (step p n (by omega) h).trans (cut p n hn)
  · intro δ hd
    obtain ⟨e,he,eh,step⟩ := H.at_one 2 le_rfl δ hd
    refine ⟨e,he,eh,17,?_⟩
    intro p n _ hn h
    rw [coreProb_eq p (by omega : 2 ≤ n)] at h
    exact (step p n (by omega) h).trans (cut p n hn)

#print axioms narrow_iff_finite_rsw
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
