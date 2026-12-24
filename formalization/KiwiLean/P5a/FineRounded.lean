module

public import KiwiLean.P5a.FineGridEvent
public import KiwiLean.P5a.DyadicRounded

/-! # Unit-precision rounded estimates simultaneously at every fine level

This is unconditional on the path apart from the stated upper bound
on occupation. The good set already includes both clock events. -/

@[expose] public section
namespace KiwiLean.P5a
open Real Finset Filter MeasureTheory ClockGrid SparseReplay

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ} {c : ℝ}

theorem ClockLaw.fine_rounded (h : ClockLaw X μ) (k : ℕ)
    (hc : 1 ≤ c) (hC : ∀ x, clock μ (X 0) x ≤ c/2) :
    ∀ᶠ N : ℕ in atTop,
      let n := (2^N : ℕ)^2
      let d := N+k+1
      let r := -(2^(N+k) : ℤ)
      let M := clockMass μ X
      let H := clockIntervalConstant μ X
      let B := movingConstant μ X c
      let C := scanConstant μ X c
      ∃ E : Set Ω, μ.real E ≤ 6 * (1/(n:ℝ)^7) ∧ ∀ ω ∉ E,
        let K := clock μ (X 0)
        let W := walk (sample X ω)
        ∀ i : ℕ, (log n)^(3/2:ℝ) ≤ (2:ℝ)^i →
        (2:ℝ)^i ≤ 2*(2*M + 256*H^2 + 32*H) * (log n)^3 →
        occupation K W n r (2^d) / (2:ℝ)^d ≤ (2:ℝ)^i →
        ∀ z, IsSchedule r (2^d) z → ∀ m ∈ Ico (start (log n)) d,
          RoundedCost (density K W z n r d) (comparisonTree μ (X 0) W z n r d c)
            ((2:ℝ)^i) (roundedBound μ X c B C) m := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let B := movingConstant μ X c
  let C := scanConstant μ X c
  have hB : 0 ≤ B := by unfold B movingConstant; dsimp; positivity
  have h₀ : 0 ≤ C := h.scanConstant_nonneg hc
  let P (n : ℕ) (r : ℤ) (d i m : ℕ) (ω : Ω) :=
    let ρ := (2:ℝ)^i
    let K := clock μ (X 0)
    let W := walk (sample X ω)
    m+1 < d → VarianceInputs μ (X 0) W n r d ρ B →
    ChargesAt K W n r d ρ c C → occupation K W n r (2^d) / (2:ℝ)^d ≤ ρ →
    ∀ z, IsSchedule r (2^d) z →
      RoundedCost (density K W z n r d) (comparisonTree μ (X 0) W z n r d c)
        ρ (roundedBound μ X c B C) (m+1)
  have hp (n r d i m) (g : FineRange n d i m (clockMass μ X)) :
      ∃ E : Set Ω, μ.real E ≤ ((i:ℝ)+1) * (1/(n:ℝ)^10) ∧ ∀ ω ∉ E, P n r d i m ω := by
    by_cases hd : m+1 < d
    · obtain ⟨E,hE,he⟩ := h.rounded_estimate g.hn g.hh g.hM g.hL g.hm hd g.hN g.hmd g.hi
        g.hr g.hu g.hl g.hbase g.hsmall hc hC h₀ hB r
      exact ⟨E,hE,fun ω hω _ => he ω hω⟩
    exact ⟨∅,by rw [measureReal_empty]; positivity,fun _ _ h' => False.elim (hd h')⟩
  filter_upwards [h.fine_inputs k hc hC,h.fine_charges k hc hC,h.fine_grid k P hp,
    eventually_ge_atTop (k+1)] with N hm hc' hg hk
  let n := (2^N : ℕ)^2
  obtain ⟨E,hE,he⟩ := hm
  obtain ⟨F,hF,hf⟩ := hc'
  obtain ⟨G,hG,hg'⟩ := hg
  refine ⟨E ∪ F ∪ G,(measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hE hF)) hG).trans ?_),?_⟩
  · have hn : 1 ≤ (n:ℝ) := by unfold n; exact_mod_cast (one_le_pow₀ (one_le_pow₀ (by decide)))
    have hh := one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)^7)
      (pow_le_pow_right₀ hn (by decide : 7 ≤ 8))
    linarith only [hh]
  intro ω hω K W i hlo hhi ho z hz m hmi
  have hm' := mem_Ico.mp hmi
  have hL : 1 ≤ log n := (dyadic_root_geometry hk).2.2.2.1
  have hs : 1 ≤ start (log n) := by
    unfold start
    exact Nat.ceil_pos.mpr (rpow_pos_of_pos (zero_lt_one.trans_le hL) _)
  cases m with
  | zero => exact False.elim ((by decide : ¬ (1:ℕ) ≤ 0) (hs.trans hm'.1))
  | succ m =>
    exact hg' ω (fun a => hω (Or.inr a)) i hlo hhi m hm'.1 hm'.2.le hm'.2
      (he ω (fun a => hω (Or.inl (Or.inl a))) i hhi ho)
      (hf ω (fun a => hω (Or.inl (Or.inr a))) i hlo hhi ho) ho z hz

end KiwiLean.P5a

