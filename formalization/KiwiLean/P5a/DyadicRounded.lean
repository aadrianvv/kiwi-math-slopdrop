module

public import KiwiLean.P5a.DyadicInitial
public import KiwiLean.P5a.DyadicRefine

/-! # The complete rounded comparison at unit precision -/

@[expose] public section
namespace KiwiLean.P5a
open Real Finset MeasureTheory ClockGrid SparseReplay
open scoped BigOperators

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {d n m i : ℕ} {B C c : ℝ}

def ClockGrid.RoundedCost (D T : ClockTree) (ρ B : ℝ) (m : ℕ) : Prop :=
  |𝔼 p, clockWeight ρ (rounded ρ (D m p)) * T m p| ≤
    B * ρ^(1/3:ℝ) * √(codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m)

private theorem combine_rounded {x y b₁ b₂ K A : ℝ}
    (h₁ : |x| ≤ b₁*K*√A) (h₂ : |y-x| ≤ b₂*K*√A) : |y| ≤ (b₁+b₂)*K*√A := by
  calc
    |y| = |y-x+x| := by rw [sub_add_cancel]
    _ ≤ |y-x|+|x| := abs_add_le _ _
    _ ≤ b₂*K*√A + b₁*K*√A := add_le_add h₂ h₁
    _ = _ := by ring

noncomputable def SparseReplay.roundedBound (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (c B C : ℝ) := initialBound μ X c B C + refineBound μ X c B C

theorem ClockLaw.rounded_estimate (h : ClockLaw X μ) (hn : 2 ≤ n) (hn' : n ≤ (2^d)^2)
    (hM : clockMass μ X < log n) (hL : 1 ≤ log n)
    (hm : start (log n) ≤ m+1) (hd : m+1 < d)
    (hN : (log n)^12 ≤ (2:ℝ)^(m+1)) (hmd : (d:ℝ) ≤ 2*log n) (hi : i ≤ d)
    (hr : (log n)^(3/2:ℝ) ≤ (2:ℝ)^i) (hu : (2:ℝ)^i ≤ (log n)^4)
    (hl : 1 ≤ log (2*(2:ℝ)^i))
    (hbase : √((2:ℝ)^i) * log (2*(2:ℝ)^i)^4 ≤ ((2:ℝ)^i)^(2/3:ℝ))
    (hsmall : 48 * √(√((2:ℝ)^i) * log (2*(2:ℝ)^i)^4) * log (2*(2:ℝ)^i)^2 ≤
      ((2:ℝ)^i)^(1/3:ℝ))
    (hc : 1 ≤ c) (hC : ∀ x, clock μ (X 0) x ≤ c/2) (h₀ : 0 ≤ C) (hB : 0 ≤ B) (r : ℤ) :
    ∃ E : Set Ω, μ.real E ≤ ((i:ℝ)+1) * (1/(n:ℝ)^10) ∧ ∀ ω ∉ E,
      let ρ := (2:ℝ)^i
      let K := clock μ (X 0)
      let W := walk (sample X ω)
      VarianceInputs μ (X 0) W n r d ρ B →
      ChargesAt K W n r d ρ c C → occupation K W n r (2^d) / (2:ℝ)^d ≤ ρ →
      ∀ z, IsSchedule r (2^d) z →
        RoundedCost (density K W z n r d) (comparisonTree μ (X 0) W z n r d c)
          ρ (roundedBound μ X c B C) (m+1) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨E,hE,he⟩ := h.initial_estimate hn hn' hM hL hm hd hN hmd hi hr hu hl hbase
    hc hC h₀ hB r
  have hN' := (le_self_pow₀ hL (by decide : (12:ℕ) ≠ 0)).trans hN
  obtain ⟨F,hF,hf⟩ := h.ladder_estimate hn hn' hM hL hm hd hN' hr hl hsmall hc hC h₀ hB r
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (by ring)),?_⟩
  intro ω hω ρ K W hvar hcharge hocc z hz
  have h₁ := he ω (fun h' => hω (Or.inl h')) hvar hcharge hocc z hz
  have h₂ := hf ω (fun h' => hω (Or.inr h')) hvar hcharge hocc z hz
  simp only [mul_one] at h₂
  exact combine_rounded h₁ h₂

end KiwiLean.P5a
