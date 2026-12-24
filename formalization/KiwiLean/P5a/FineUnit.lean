module

public import KiwiLean.P5a.UnitAbs
public import KiwiLean.P5a.UnitWeights

/-! # The unrounded auxiliary bounds at all fine levels

The self-referenced layer controls both correction endpoints and the
weight change. The parent-referenced layer supplies the other half of
the absolute comparison needed for unrounding. -/

@[expose] public section
namespace KiwiLean.P5a
open Real Finset Filter MeasureTheory ClockGrid SparseReplay
open scoped BigOperators

set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {c C : ℝ} {d n i m : ℕ}

structure UnitControls (D F T : ClockTree) (ρ V C : ℝ) (s d : ℕ) : Prop where
  endpoint : ∀ m ∈ Icc s d, (𝔼 p, |F m p|) ≤ absBound V C * ρ^(2/3:ℝ)
  comparison : ∀ m ∈ Ico s d, (𝔼 p, |T m p|) ≤ 2*(absBound V C * ρ^(2/3:ℝ))
  weights : ∀ m ∈ Ico s d, weightChange ρ D F m ≤
    levelLoss ρ D (m+1)/2 + changeBound V C * ρ^(1/3:ℝ)

private theorem fine_log_bound {M : ℝ} (g : FineRange n d i m M) :
    1 ≤ i ∧ log (2*(2:ℝ)^i) ≤ ((2:ℝ)^i)^(1/3:ℝ) := by
  let L := log (2*(2:ℝ)^i)
  have hl : 1 ≤ L := g.hl
  have hb : 1 ≤ √(√((2:ℝ)^i) * L^4) :=
    Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le
      (Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))) (one_le_pow₀ hl))
  have hs : 48*L ≤ ((2:ℝ)^i)^(1/3:ℝ) := by
    refine le_trans ?_ g.hsmall
    have hu := mul_le_mul_of_nonneg_right hb (sq_nonneg L)
    have ht := le_self_pow₀ hl (by decide : (2:ℕ) ≠ 0)
    change 48*L ≤ 48*√(√((2:ℝ)^i) * L^4)*L^2
    linarith only [hu,ht]
  refine ⟨?_,by change L ≤ _; linarith only [hl,hs]⟩
  by_contra ht
  have he : i = 0 := by omega
  rw [he,pow_zero,one_rpow] at hs
  linarith only [hs,hl]

private def UnitAt (μ : Measure Ω) (X : ℕ → Ω → ℝ) (c C : ℝ)
    (n : ℕ) (r : ℤ) (d i m : ℕ) (ω : Ω) : Prop :=
  let ρ := (2:ℝ)^i
  let V := unitVariance μ (X 0)
  let K := clock μ (X 0)
  let W := walk (sample X ω)
  ChargesAt K W n r d ρ c C → occupation K W n r (2^d) / (2:ℝ)^d ≤ ρ →
  ∀ z, IsSchedule r (2^d) z →
    let D := density K W z n r d
    let F := correctionTree μ (X 0) W z n r d c
    let A := absBound V C * ρ^(2/3:ℝ)
    (𝔼 p, |F (m+1) p|) ≤ A ∧
    (𝔼 p : ClockNode (m+1), |cutValue μ (X 0) W z n r d c clockParent p|) ≤ A ∧
    weightChange ρ D F m ≤ levelLoss ρ D (m+1)/2 + changeBound V C * ρ^(1/3:ℝ)

private theorem ClockLaw.unit_at (h : ClockLaw X μ) (hc : 1 ≤ c)
    (hC : ∀ x, clock μ (X 0) x ≤ c/2) (h₀ : 0 ≤ C) (r : ℤ)
    (g : FineRange n d i m (clockMass μ X)) :
    ∃ E : Set Ω, μ.real E ≤ ((i:ℝ)+1) * (1/(n:ℝ)^10) ∧ ∀ ω ∉ E,
      UnitAt μ X c C n r d i m ω := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hK := clock_nonneg (h.square.integrable (by norm_num)) h.centered
  have hρ : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
  have hv := (unitVariance_pos μ (X 0)).le
  obtain ⟨hi,hl⟩ := fine_log_bound g
  obtain ⟨E,hE,he⟩ := h.unit_estimate (r := r) g hc hC h₀ g.hd id
    (fun _ => Subset.rfl) (by omega)
  obtain ⟨F,hF,hf⟩ := h.unit_estimate (r := r) g hc hC h₀ (Nat.le_of_succ_le g.hd)
    clockParent (fun p => parent_subset g.hd p) (width_split g.hd).le
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans ?_),?_⟩
  · have hh : (1:ℝ) ≤ i := by exact_mod_cast hi
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1/(n:ℝ)^10)]
  intro ω hω hcharge hocc z hz D G A
  let ρ := (2:ℝ)^i
  let V := unitVariance μ (X 0)
  have hs : UnitEstimate ρ V C (D (m+1)) (G (m+1)) :=
    he ω (fun a => hω (Or.inl a)) hcharge hocc z hz
  have hp := hf ω (fun a => hω (Or.inr a)) hcharge hocc z hz
  have hmean (j) : (𝔼 p, D j p) ≤ ρ := (density_mean_le hK hz j).trans hocc
  have hh : (𝔼 p, D m (clockParent p)) ≤ ρ := (mean_parent (D m)).trans_le (hmean m)
  exact ⟨hs.absolute hv h₀ (show ρ = (2:ℝ)^i from rfl) g.hl g.hbase (hmean _),
    hp.absolute hv h₀ (show ρ = (2:ℝ)^i from rfl) g.hl g.hbase hh,
    UnitEstimate.weight_change (D := D) (F := G) hs hv h₀ hρ g.hl hl (density_nonneg hK) hmean⟩

theorem ClockLaw.fine_unit (h : ClockLaw X μ) (k : ℕ)
    (hc : 1 ≤ c) (hC : ∀ x, clock μ (X 0) x ≤ c/2) :
    ∀ᶠ N : ℕ in atTop,
      let n := (2^N : ℕ)^2
      let d := N+k+1
      let r := -(2^(N+k) : ℤ)
      let M := clockMass μ X
      let H := clockIntervalConstant μ X
      let V := unitVariance μ (X 0)
      let C := scanConstant μ X c
      ∃ E : Set Ω, μ.real E ≤ 3 * (1/(n:ℝ)^7) ∧ ∀ ω ∉ E,
        let K := clock μ (X 0)
        let W := walk (sample X ω)
        ∀ i : ℕ, (log n)^(3/2:ℝ) ≤ (2:ℝ)^i →
        (2:ℝ)^i ≤ 2*(2*M + 256*H^2 + 32*H) * (log n)^3 →
        occupation K W n r (2^d) / (2:ℝ)^d ≤ (2:ℝ)^i →
        ∀ z, IsSchedule r (2^d) z →
          UnitControls (density K W z n r d) (correctionTree μ (X 0) W z n r d c)
            (comparisonTree μ (X 0) W z n r d c) ((2:ℝ)^i) V C (start (log n)) d := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let C := scanConstant μ X c
  have h₀ : 0 ≤ C := h.scanConstant_nonneg hc
  have hp := h.fine_grid k (UnitAt μ X c C) (fun _ r _ _ _ => h.unit_at hc hC h₀ r)
  filter_upwards [h.fine_charges k hc hC,hp,eventually_ge_atTop (k+1)] with N hm hg hk
  let n := (2^N : ℕ)^2
  let d := N+k+1
  obtain ⟨E,hE,he⟩ := hm
  obtain ⟨G,hG,hg'⟩ := hg
  refine ⟨E ∪ G,(measureReal_union_le _ _).trans ((add_le_add hE hG).trans ?_),?_⟩
  · have hn : 1 ≤ (n:ℝ) := by unfold n; exact_mod_cast (one_le_pow₀ (one_le_pow₀ (by decide)))
    have hh := one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)^7)
      (pow_le_pow_right₀ hn (by decide : 7 ≤ 8))
    linarith only [hh]
  intro ω hω K W i hlo hhi ho z hz
  have hL : 1 ≤ log n := (dyadic_root_geometry hk).2.2.2.1
  have hs : 1 ≤ start (log n) := by
    unfold start
    exact Nat.ceil_pos.mpr (rpow_pos_of_pos (zero_lt_one.trans_le hL) _)
  have hu (m : ℕ) (hm : start (log n) ≤ m+1) (hd : m+1 ≤ d) :=
    hg' ω (fun a => hω (Or.inr a)) i hlo hhi m hm hd
      (he ω (fun a => hω (Or.inl a)) i hlo hhi ho) ho z hz
  let r := -(2^(N+k) : ℤ)
  have ha (m : ℕ) (hm : m ∈ Icc (start (log n)) d) :
      (𝔼 p, |correctionTree μ (X 0) W z n r d c m p|) ≤
        absBound (unitVariance μ (X 0)) C * ((2:ℝ)^i)^(2/3:ℝ) := by
    obtain ⟨hm,hd⟩ := mem_Icc.mp hm
    cases m with
    | zero => omega
    | succ m => exact (hu m hm hd).1
  refine ⟨ha,?_,?_⟩
  · intro m hm
    obtain ⟨hm,hd⟩ := mem_Ico.mp hm
    exact comparison_absolute hd (ha _ (mem_Icc.mpr ⟨hm,hd.le⟩))
      (hu m (Nat.le_succ_of_le hm) hd).2.1
  intro m hm
  obtain ⟨hm,hd⟩ := mem_Ico.mp hm
  exact (hu m (Nat.le_succ_of_le hm) hd).2.2

end KiwiLean.P5a

