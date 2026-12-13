module

public import KiwiLean.P5a.DyadicLadder
public import KiwiLean.P5a.MovingJoint

/-! # Uniformization of one fine-level estimate

All later one-level events can use the same geometric and asymptotic
hypotheses and the same finite union over densities and depths. -/

@[expose] public section
namespace KiwiLean.P5a
open Real Finset Filter MeasureTheory ClockGrid SparseReplay

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {d n m i : ℕ} {M : ℝ}

structure FineRange (n d i m : ℕ) (M : ℝ) : Prop where
  hn : 2 ≤ n
  hh : n ≤ (2^d)^2
  hM : M < log n
  hL : 1 ≤ log n
  hm : start (log n) ≤ m+1
  hd : m+1 ≤ d
  hN : (log n)^12 ≤ (2:ℝ)^(m+1)
  hmd : (d:ℝ) ≤ 2*log n
  hi : i ≤ d
  hr : (log n)^(3/2:ℝ) ≤ (2:ℝ)^i
  hu : (2:ℝ)^i ≤ (log n)^4
  hl : 1 ≤ log (2*(2:ℝ)^i)
  hbase : √((2:ℝ)^i) * log (2*(2:ℝ)^i)^4 ≤ ((2:ℝ)^i)^(2/3:ℝ)
  hsmall : 48 * √(√((2:ℝ)^i) * log (2*(2:ℝ)^i)^4) * log (2*(2:ℝ)^i)^2 ≤
    ((2:ℝ)^i)^(1/3:ℝ)

theorem FineRange.log_le (g : FineRange n d i m M) : log n ≤ (2:ℝ)^(m+1) :=
  (le_self_pow₀ g.hL (by decide : (12:ℕ) ≠ 0)).trans g.hN

theorem ClockLaw.fine_grid (h : ClockLaw X μ) (k : ℕ)
    (P : ℕ → ℤ → ℕ → ℕ → ℕ → Ω → Prop)
    (hp : ∀ n r d i m, FineRange n d i m (clockMass μ X) →
      ∃ E : Set Ω, μ.real E ≤ ((i:ℝ)+1) * (1/(n:ℝ)^10) ∧ ∀ ω ∉ E, P n r d i m ω) :
    ∀ᶠ N : ℕ in atTop,
      let n := (2^N : ℕ)^2
      let d := N+k+1
      let r := -(2^(N+k) : ℤ)
      let M := clockMass μ X
      let H := clockIntervalConstant μ X
      ∃ E : Set Ω, μ.real E ≤ 1/(n:ℝ)^7 ∧ ∀ ω ∉ E, ∀ i : ℕ,
        (log n)^(3/2:ℝ) ≤ (2:ℝ)^i →
        (2:ℝ)^i ≤ 2*(2*M + 256*H^2 + 32*H) * (log n)^3 →
        ∀ m : ℕ, start (log n) ≤ m+1 → m+1 ≤ d → P n r d i m ω := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let A := 2 * (2*clockMass μ X + 256*(clockIntervalConstant μ X)^2 +
    32*clockIntervalConstant μ X)
  have ht : Tendsto (fun N : ℕ => log (↑((2^N)^2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono log_dyadic_lower tendsto_natCast_atTop_atTop
  obtain ⟨x,hx⟩ := eventually_atTop.mp ScanBudget.eventually_base_le
  obtain ⟨y,hy⟩ := eventually_atTop.mp eventually_refinement_small
  filter_upwards [eventually_ge_atTop (k+1),eventually_ge_atTop 2,ht.eventually_ge_atTop A,
    ht.eventually_ge_atTop x,ht.eventually_ge_atTop y,ht.eventually_ge_atTop (exp 1),
    ht.eventually (eventually_gt_atTop (clockMass μ X)),
    ht.eventually (start_large 12 (by norm_num))] with N hk hN ha hx' hy' he hM hs
  let n := (2^N : ℕ)^2
  let d := N+k+1
  let r := -(2^(N+k) : ℤ)
  obtain ⟨hn,hd,hn',hL,hmd⟩ := dyadic_root_geometry hk
  have h₁₂ : (log n)^12 ≤ (2:ℝ)^start (log n) := by simpa only [Real.rpow_ofNat] using hs
  have hdn : d+1 ≤ n := d.lt_two_pow_self.trans_le hd
  have hsingle (p : ℕ × ℕ) : ∃ E : Set Ω, μ.real E ≤ (n:ℝ) * (1/(n:ℝ)^10) ∧
      ∀ ω ∉ E, FineRange n d p.1 p.2 (clockMass μ X) → P n r d p.1 p.2 ω := by
    by_cases g : FineRange n d p.1 p.2 (clockMass μ X)
    · obtain ⟨E,hE,he'⟩ := hp n r d p.1 p.2 g
      have hh : (p.1:ℝ)+1 ≤ n := by exact_mod_cast (Nat.succ_le_succ g.hi).trans hdn
      exact ⟨E,hE.trans (mul_le_mul_of_nonneg_right hh (by positivity)),fun ω hω _ => he' ω hω⟩
    exact ⟨∅,by rw [measureReal_empty]; positivity,fun _ _ h' => False.elim (g h')⟩
  choose E hE hgood using hsingle
  let T := range (d+1) ×ˢ range (d+1)
  refine ⟨⋃ p ∈ T, E p,?_,?_⟩
  · have hh : (T.card : ℝ) ≤ (n:ℝ)^2 := by
      rw [show T.card = (d+1)*(d+1) by simp [T],Nat.cast_mul,← sq]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hdn) 2
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun p _ => hE p).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq ?_
    have hp' : 0 < (n:ℝ) := Nat.cast_pos.mpr (show 0 < n from by unfold n; positivity)
    change (n:ℝ)^2 * (n * (1/(n:ℝ)^10)) = 1/(n:ℝ)^7
    field_simp
  intro ω hω i hr hu m hm hm'
  have hu' : (2:ℝ)^i ≤ (log n)^4 := by
    calc
      _ ≤ A * (log n)^3 := hu
      _ ≤ log n * (log n)^3 := mul_le_mul_of_nonneg_right ha (pow_nonneg (zero_le_one.trans hL) _)
      _ = _ := by ring
  have hi : i ≤ d := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    exact (hu'.trans ((pow_le_pow_right₀ hL (by decide : 4 ≤ 12)).trans h₁₂)).trans
      (pow_le_pow_right₀ (by norm_num) (dyadic_start hN))
  have h₀ : log n ≤ (2:ℝ)^i := by
    refine le_trans ?_ hr
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hL (by norm_num : (1:ℝ) ≤ 3/2)
  have hl : 1 ≤ log (2 * (2:ℝ)^i) := by
    have hh := log_le_log (exp_pos 1) ((show exp 1 ≤ log n from he).trans
      (h₀.trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2))))
    rwa [log_exp] at hh
  have ht' : (i,m) ∈ T := mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  exact hgood (i,m) ω (fun a => hω (Set.mem_iUnion₂.mpr ⟨(i,m),ht',a⟩))
    ⟨hn,hn',hM,hL,hm,hm',h₁₂.trans (pow_le_pow_right₀ (by norm_num) hm),hmd,hi,hr,hu',hl,
      hx _ ((show x ≤ log n from hx').trans h₀),hy _ ((show y ≤ log n from hy').trans h₀)⟩

end KiwiLean.P5a
