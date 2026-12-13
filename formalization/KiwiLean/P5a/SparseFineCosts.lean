module

public import KiwiLean.P5a.SparseInputs
public import KiwiLean.P5a.SparseCosts

/-! # The two normalized description-length bounds at all fine levels

The same event pays for the parent and child transcripts, all nonempty
selections and every real precision at least one. -/

@[expose] public section
namespace KiwiLean.P5a
open Finset Filter MeasureTheory Real ClockGrid SparseReplay
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {d n m : ℕ} {r : ℤ} {ρ C c u v : ℝ} {K : ℝ → ℝ}
    {U : ℕ → ℝ} {z : ℕ → ℤ} {S : Finset (ClockNode m)}

def SparseReplay.ChargesAt (K : ℝ → ℝ) (U : ℕ → ℝ) (n : ℕ) (r : ℤ) (d : ℕ)
    (ρ c C : ℝ) : Prop :=
  ∀ m : ℕ, start (log n) ≤ m → m ≤ d → ∀ S : Finset (ClockNode m), S.Nonempty →
    ∀ z, IsSchedule r (2^d) z → ∀ u : ℝ, 1 ≤ u →
      ChargeBound K U S r d (c*u) z n ρ C

theorem SparseReplay.ChargesAt.sparse (h : ChargesAt K U n r d ρ c C)
    (hK : ∀ x, 0 ≤ K x) (hc : 1 ≤ c) (hC : ∀ x, K x ≤ c/2)
    (hρ : 1 ≤ ρ) (hS : S.Nonempty) (hm : start (log n) ≤ m) (hd : m < d)
    (hz : IsSchedule r (2^d) z) (h₀ : 0 ≤ C)
    (hocc : occupation K U n r (2^d) / (2:ℝ)^d ≤ ρ) :
    let D := density K U z n r d
    let A := codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m
    let p := S.card / (2:ℝ)^m
    let L := packet K U S r d ρ (c*ρ^(2/3:ℝ)) z n
    ((L.length:ℝ) + log n) / (2:ℝ)^m ≤
      packetConstant C * p * (1 + log (1/p))^2 * (1 + log A) + log n / (2:ℝ)^m := by
  have hR := one_le_rpow hρ (by norm_num : (0:ℝ) ≤ 2/3)
  exact sparse_cost hK hc hC hρ hS hd hz h₀ hocc (h m hm hd.le S hS z hz _ hR)
    (h _ (by omega) hd _ (SparseGrid.children_nonempty hS) z hz _ hR)

theorem SparseReplay.ChargesAt.refine (h : ChargesAt K U n r d ρ c C)
    (hK : ∀ x, 0 ≤ K x) (hc : 1 ≤ c) (hC : ∀ x, K x ≤ c/2)
    (hρ : 1 ≤ ρ) (hv : 1 ≤ v) (hvu : v ≤ u) (hu : u ≤ ρ^(2/3:ℝ))
    (hm : start (log n) ≤ m) (hd : m < d) (hz : IsSchedule r (2^d) z) (h₀ : 0 ≤ C)
    (hocc : occupation K U n r (2^d) / (2:ℝ)^d ≤ ρ) :
    let D := density K U z n r d
    let A := codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m
    let L := fun s => packet K U (univ : Finset (ClockNode m)) r d ρ (c*s) z n
    (((PolicyCode.pair (L v, L u)).length:ℝ) + log n) / (2:ℝ)^m ≤
      (1 + 6*packetConstant C) * (1 + log A + log (ρ^(2/3:ℝ)/v)) + log n / (2:ℝ)^m :=
  refine_cost hK hc hC hρ hv hvu hu hd hz h₀ hocc
    (h m hm hd.le _ univ_nonempty z hz _ (hv.trans hvu))
    (h (m+1) (by omega) hd _ (SparseGrid.children_nonempty univ_nonempty) z hz _ (hv.trans hvu))
    (h m hm hd.le _ univ_nonempty z hz _ hv)
    (h (m+1) (by omega) hd _ (SparseGrid.children_nonempty univ_nonempty) z hz _ hv)

noncomputable def scanConstant (μ : Measure Ω) (X : ℕ → Ω → ℝ) (c : ℝ) :=
  chargeConstant (clockMass μ X) (movingConstant μ X c) (movingConstant μ X (12*c))

theorem ClockLaw.scanConstant_nonneg (h : ClockLaw X μ) (hc : 1 ≤ c) :
    0 ≤ scanConstant μ X c := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hm : 0 ≤ clockMass μ X := by simpa [clockMass] using sum_clock_le h.square h.centered 0 ∅
  exact chargeConstant_nonneg hm (by unfold movingConstant; dsimp; positivity)
    (by unfold movingConstant; dsimp; positivity)

theorem ClockLaw.fine_charges (h : ClockLaw X μ) (k : ℕ)
    (hc : 1 ≤ c) (hC : ∀ x, clock μ (X 0) x ≤ c/2) :
    ∀ᶠ N : ℕ in atTop,
      let n := (2^N : ℕ)^2
      let d := N+k+1
      let r := -(2^(N+k) : ℤ)
      let M := clockMass μ X
      let H := clockIntervalConstant μ X
      ∃ E : Set Ω, μ.real E ≤ 2 * (1/(n:ℝ)^8) ∧ ∀ ω ∉ E, ∀ j : ℕ,
        (log n)^(3/2:ℝ) ≤ (2:ℝ)^j →
        (2:ℝ)^j ≤ 2*(2*M + 256*H^2 + 32*H) * (log n)^3 →
        occupation (clock μ (X 0)) (walk (sample X ω)) n r (2^d) / (2:ℝ)^d ≤ (2:ℝ)^j →
        ChargesAt (clock μ (X 0)) (walk (sample X ω)) n r d ((2:ℝ)^j) c
          (scanConstant μ X c) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let A := 2 * (2*clockMass μ X + 256*(clockIntervalConstant μ X)^2 +
    32*clockIntervalConstant μ X)
  have ht : Tendsto (fun N : ℕ => log (↑((2^N)^2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono log_dyadic_lower tendsto_natCast_atTop_atTop
  obtain ⟨x,hx⟩ := eventually_atTop.mp ScanBudget.eventually_base_le
  filter_upwards [eventually_ge_atTop (k+1), eventually_ge_atTop 2, ht.eventually_ge_atTop A,
    ht.eventually_ge_atTop x, ht.eventually_ge_atTop (exp 1),
    ht.eventually (start_large 12 (by norm_num))] with N hk hN ha hx' he hs
  let n := (2^N : ℕ)^2
  obtain ⟨hn,hd,hn',h₁,_⟩ := dyadic_root_geometry hk
  have hL : (2:ℝ) ≤ log n := (show (2:ℝ) ≤ N by exact_mod_cast hN).trans (log_dyadic_lower N)
  have h₁₂ : (log n)^12 ≤ (2:ℝ)^start (log n) := by
    simpa only [Real.rpow_ofNat] using hs
  obtain ⟨E,hE,h'⟩ := h.scan_inputs hn hd hL hc hC (-(2^(N+k) : ℤ))
  refine ⟨E,hE,?_⟩
  intro ω hω j hj hj' hocc m hm hmd S hS z hz u hu
  have hjd : j ≤ N+k+1 := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    calc
      (2:ℝ)^j ≤ A * (log n)^3 := hj'
      _ ≤ log n * (log n)^3 := mul_le_mul_of_nonneg_right ha (pow_nonneg (zero_le_one.trans h₁) _)
      _ = (log n)^4 := by ring
      _ ≤ (log n)^12 := pow_le_pow_right₀ h₁ (by decide)
      _ ≤ (2:ℝ)^start (log n) := h₁₂
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (dyadic_start hN)
  have h₀ : log n ≤ (2:ℝ)^j := by
    refine le_trans ?_ hj
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1:ℝ) ≤ 3/2)
  have hl : 1 ≤ log (2 * (2:ℝ)^j) := by
    have hh := log_le_log (exp_pos 1) ((show exp 1 ≤ log n from he).trans
      (h₀.trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2))))
    rwa [log_exp] at hh
  have hK := clock_nonneg (h.square.integrable (by norm_num)) h.centered
  have hM : 0 ≤ clockMass μ X := by simpa [clockMass] using sum_clock_le h.square h.centered 0 ∅
  have hcu := le_mul_of_one_le_right (zero_le_one.trans hc) hu
  refine charge_of_inputs hK hM (sum_clock_le h.square h.centered) ((zero_lt_one.trans_le hc).trans_le hcu)
    (fun t => (hC t).trans (div_le_div_of_nonneg_right hcu (by norm_num))) hS hmd hn' hz hL
    (h₁₂.trans (pow_le_pow_right₀ (by norm_num) hm)) (one_le_pow₀ (by norm_num)) hl
    (by unfold movingConstant; dsimp; positivity) (by unfold movingConstant; dsimp; positivity)
    (hx _ ((show x ≤ log n from hx').trans h₀)) (h' ω hω j hjd ?_)
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hocc

end KiwiLean.P5a
