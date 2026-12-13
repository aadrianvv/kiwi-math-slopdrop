module

public import KiwiLean.P5a.UnitCode
public import KiwiLean.P5a.UnitVariance
public import KiwiLean.P5a.FineGridEvent

/-! # Exact concentration of weighted unit-precision cuts

Both the own-block and the parent-block versions have the same code
budget, including the terminal level. -/

@[expose] public section
namespace KiwiLean.P5a
open Finset MeasureTheory Real ClockGrid SparseReplay
open scoped BigOperators

set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {m d n j i : ℕ} {r : ℤ} {ρ C c : ℝ} {z : ℕ → ℤ}

namespace SparseReplay

def UnitEstimate (ρ V C : ℝ) (D F : ClockNode m → ℝ) : Prop :=
  ∀ a : ClockNode m → ℤ, (∀ p, |coeff ρ a p| ≤ 2) →
    let R := unitConstant C * log (2*ρ)
    |𝔼 p, coeff ρ a p * F p| ≤
      56 * (√(V * (𝔼 p, (coeff ρ a p)^2 * D p) * R) + 16*R)

noncomputable def unitLayer (μ : Measure Ω) (X : ℕ → Ω → ℝ) (r : ℤ) (d : ℕ)
    (ρ c : ℝ) (B : ClockNode m → ClockNode j) (x : UnitIndex m) :=
  layer μ X univ r d c (readUnit m ρ c r d x.2)
    (fun p => block r d (B p)) (coeff ρ x.1)

theorem unit_sum (h : ClockLaw X μ) (hc : 0 < c) (hC : ∀ x, clock μ (X 0) x ≤ c/2)
    (hd : m+1 ≤ d) (hz : IsSchedule r (2^d) z) (B : ClockNode (m+1) → ClockNode j)
    (a : ClockNode (m+1) → ℝ) (n : ℕ) (ω : Ω) :
    let l := encode μ X (univ : Finset (ClockNode (m+1))) r d c z n ω
    let W := walk (sample X ω)
    let L := layer μ X univ r d c l (fun p => block r d (B p)) a
    ∑ t ∈ range n, L.obs μ X t ω =
      width d (m+1) * ∑ p, a p * cutValue μ (X 0) W z n r d c B p := by
  intro l W L
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hK := clock_nonneg (h.square.integrable (by norm_num)) h.centered
  have he (t) : L.obs μ X t ω =
      ∑ p, a p * cutStep μ (X 0) W z n r d c B p t (W (t+1) - W t) := by
    have hh : W (t+1) - W t = X t ω := by simp [W, walk, sum_range_succ, sample]
    rw [hh]
    exact layer_eval h hc hC hd hz univ (fun p => block r d (B p))
      (fun _ _ => block_nonempty _ _ _) a n t ω (X t ω)
  simp_rw [he]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum,cutStep_sum hK hc hC hz.1 hd]
  ring

theorem unit_variance (h : ClockLaw X μ) (hc : 0 < c) (hC : ∀ x, clock μ (X 0) x ≤ c/2)
    (hd : m+1 ≤ d) (hj : j ≤ d) (hz : IsSchedule r (2^d) z) (B : ClockNode (m+1) → ClockNode j)
    (hb : ∀ p, block r d p ⊆ block r d (B p)) (hw : width d j ≤ 2*width d (m+1))
    (a : ClockNode (m+1) → ℝ) (n : ℕ) (ω : Ω) :
    let l := encode μ X (univ : Finset (ClockNode (m+1))) r d c z n ω
    let W := walk (sample X ω)
    let D := density (clock μ (X 0)) W z n r d
    let L := layer μ X univ r d c l (fun p => block r d (B p)) a
    L.variance μ X n ω ≤ width d (m+1) * (2:ℝ)^d *
      (unitVariance μ (X 0) * (𝔼 p, (a p)^2 * D j (B p))) := by
  intro l W D L
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  refine le_trans (le_of_eq ?_)
    (cutStep_variance (S := W) h.square h.centered h.near hc hC hz.1 hd hj B hb hw a)
  unfold MovingPolicy.variance MovingPolicy.varianceAt frozenVariance
  refine sum_congr rfl fun t _ => integral_congr_ae (ae_of_all _ fun x => ?_)
  exact congrArg (fun u : ℝ => u^2) (layer_eval h hc hC hd hz univ (fun p => block r d (B p))
    (fun _ _ => block_nonempty _ _ _) a n t ω (X 0 x))

end SparseReplay

theorem ClockLaw.unit_estimate (h : ClockLaw X μ) (g : FineRange n d i m (clockMass μ X))
    (hc : 1 ≤ c) (hC : ∀ x, clock μ (X 0) x ≤ c/2) (h₀ : 0 ≤ C)
    (hj : j ≤ d) (B : ClockNode (m+1) → ClockNode j)
    (hb : ∀ p, block r d p ⊆ block r d (B p)) (hw : width d j ≤ 2*width d (m+1)) :
    ∃ E : Set Ω, μ.real E ≤ 1/(n:ℝ)^10 ∧ ∀ ω ∉ E,
      let ρ := (2:ℝ)^i
      let K := clock μ (X 0)
      let W := walk (sample X ω)
      ChargesAt K W n r d ρ c C → occupation K W n r (2^d) / (2:ℝ)^d ≤ ρ →
      ∀ z, IsSchedule r (2^d) z →
        UnitEstimate ρ (unitVariance μ (X 0)) C
          (fun p => density K W z n r d j (B p)) (cutValue μ (X 0) W z n r d c B) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let w := (width d (m+1) : ℝ)
  let S := (univ : Finset (ClockNode (m+1)))
  have hp : 0 < w := Nat.cast_pos.mpr (width_pos _ _)
  have hc' := zero_lt_one.trans_le hc
  have hK := clock_nonneg (h.square.integrable (by norm_num)) h.centered
  obtain ⟨E,hE,he⟩ := h.moving_policy_code g.hn unitCode unitCode_injective
    (unitLayer μ X r d ((2:ℝ)^i) c B) (fun _ => 4*w)
    (fun _ => layer_predictable h _ _ _ _ _ _ _ _) (fun _ => by positivity)
  refine ⟨E,hE,?_⟩
  intro ω hω ρ K W hcharge hocc z hz a ha R
  let D := density K W z n r d
  let l := encode μ X S r d c z n ω
  let u := unitWord (m+1) ρ c D r d l
  let b := coeff ρ a
  have hf : UnitFits (m+1) ρ r d D l :=
    ⟨h.rounded_root g.hh g.hM (zero_lt_one.trans_le g.hL) g.hr hz W,SparseScan.records_length⟩
  have hh := he ω hω (a,u)
  dsimp only [unitLayer,u] at hh
  rw [readUnit_word hf] at hh
  have hd : ChargeBound K W S r d c z n ρ C := by
    simpa only [mul_one] using hcharge _ g.hm g.hd S univ_nonempty z hz _ le_rfl
  have hbits := unit_bits hK hc hC (one_le_pow₀ (by norm_num)) g.hl g.log_le g.hd hz h₀
    hocc hd a ha
  have hwidth (t : ℕ) (_ : t < n) :
      (layer μ X S r d c l (fun p => block r d (B p)) b).width t ω ≤ 4*w := by
    have ht := layer_width (w := width d j) h hc' hC S r d l (fun p => block r d (B p))
      (fun p _ => hb p) (fun p _ => ⟨left r d (B p), Subset.rfl⟩) b (fun p _ => ha p) t ω
    have hv : (width d j:ℝ) ≤ 2*w := by unfold w; exact_mod_cast hw
    linarith only [ht,hv]
  have hv := hh hwidth _ (unit_variance h hc' hC g.hd hj hz B hb hw b n ω)
  rw [unit_sum h hc' hC g.hd hz B b n ω] at hv
  have hvar : 0 ≤ unitVariance μ (X 0) * (𝔼 p, (b p)^2 * D j (B p)) :=
    mul_nonneg (unitVariance_pos _ _).le (expect_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (density_nonneg hK _ _))
  have heq : (2:ℝ)^(m+1)*w = (2:ℝ)^d := by unfold w; exact_mod_cast width_mul g.hd
  have ht := normalize_radius hp (by positivity) heq (by norm_num : (0:ℝ) ≤ 4) hvar hbits hv
  rw [expect_eq_sum_div_card,card_univ,SparseGrid.card_clockNode,Nat.cast_pow,Nat.cast_ofNat,abs_div,
    abs_of_pos (by positivity : 0 < (2:ℝ)^(m+1))]
  rw [show (4:ℝ)*4 = 16 by norm_num] at ht
  exact ht

end KiwiLean.P5a
