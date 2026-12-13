import KiwiLean.P5d.CubicMesh
import KiwiLean.P5d.GridGain

/-! Arithmetic of the physical and auxiliary scales. The spare
unit of gain at each level absorbs every finite initial deficit,
including the random initial stage discarded by Borel-Cantelli. -/
namespace KiwiLean.P5d.Tree
open Filter Real MeasureTheory
open scoped Topology
noncomputable section

def Growth (K : ℕ → ℕ) (γ : ℝ) :=
  ∀ b : ℝ, 0 < b → b < γ → ∀ᶠ i : ℕ in atTop,
    1+b*(((i:ℝ)+2)^3-((i:ℝ)+1)^3) ≤ logb 2 (K i)

variable {K : ℕ → ℕ} {d : ℕ} {B : ProbabilityMeasure (WalkPath d)}

theorem growth_of_gain (h : ∀ᶠ i : ℕ in atTop,
    0 < K i ∧ a B (scale i) ≤ 33*(scale i:ℝ)^14*K i) : Growth K (gamma B) := by
  intro b hb hbg
  let c := logb 2 116160 + 15*logb 2 3
  have hp : 0 < 3*(gamma B-b) := by linarith
  have ht : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h,eventually_gt_atTop 0,
    ht.eventually (eventually_ge_atTop ((|c|+30+16*b+1)/(3*(gamma B-b))))]
    with i hi hi' h₀
  have hk : 0 < scale i := by unfold scale; positivity
  have hk' : (0:ℝ) < K i := Nat.cast_pos.mpr hi.1
  have hu := grid_gain_log hk hi.1 hi.2
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (show 0 < (1/16:ℝ)*K i/2 by positivity)
    (show (1/16:ℝ)*K i/2 ≤ (K i:ℝ) by linarith only [hk'])
  have hh : logb 2 (scale i) ≤ logb 2 3 + 2*i := by
    rw [scale,Nat.cast_mul,Nat.cast_ofNat,logb_mul (by norm_num) (by positivity)]
    exact add_le_add le_rfl (square_log hi')
  have hi₁ : (1:ℝ) ≤ i := by exact_mod_cast hi'
  have hi₂ : c ≤ |c| * (i:ℝ) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hi₁)
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp h₀) (Nat.cast_nonneg i)
  have hu' := hu.trans (add_le_add (add_le_add hl le_rfl)
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 15)))
  rw [scale,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hu'
  unfold c at hi₂ he
  linarith only [hu',hi₂,he,hi₁,mul_le_mul_of_nonneg_left hi₁ hb.le]

def capacity (K : ℕ → ℕ) (L : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => capacity K L n * K (L+n)

theorem capacity_pos (hK : ∀ i, 0 < K i) (L n : ℕ) : 0 < capacity K L n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => exact Nat.mul_pos ih (hK _)

private theorem spare (g : ℕ → ℝ) (h : ∀ᶠ n in atTop, g n+1 ≤ g (n+1)) :
    Tendsto g atTop atTop := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hh (n : ℕ) (hn : N ≤ n) : g N + (n:ℝ) - N ≤ g n := by
    induction n, hn using Nat.le_induction with
    | base => linarith
    | succ k hk ih =>
      rw [Nat.cast_succ]
      linarith only [ih,hN k hk]
  refine tendsto_atTop.2 (fun r ↦ ?_)
  filter_upwards [eventually_ge_atTop N,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (r-g N+N))] with i hi hi'
  linarith only [hh i hi,hi']

variable {γ : ℝ}

theorem Growth.capacity_top (hg : Growth K γ) (hK : ∀ i, 0 < K i) (hγ : 0 < γ) (L : ℕ) :
    Tendsto (fun n ↦ 1/(capacity K L n:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n ↦ L+n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) tendsto_id
  apply tendsto_const_nhds.div_atTop
  apply spare
  filter_upwards [ht.eventually (hg _ (half_pos hγ) (half_lt_self hγ))] with n hn
  have hk : 2 ≤ K (L+n) := by
    by_contra hn'
    have h₁ := hK (L+n)
    have he : K (L+n) = 1 := by omega
    rw [he,Nat.cast_one,logb_one] at hn
    have hh : 0 ≤ (((L+n:ℕ):ℝ)+2)^3-(((L+n:ℕ):ℝ)+1)^3 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (by linarith) 3)
    linarith only [hn,mul_nonneg (half_pos hγ).le hh]
  have hw := Nat.mul_le_mul_left (capacity K L n) hk
  have := capacity_pos hK L n
  rw [capacity]
  exact_mod_cast (show capacity K L n+1 ≤ capacity K L n*K (L+n) by omega)

theorem Growth.cost (hg : Growth K γ) (hK : ∀ i, 0 < K i)
    (L : ℕ) {b : ℝ} (hb : 0 < b) (hbg : b < γ) :
    ∀ᶠ n : ℕ in atTop, 1/(capacity K L n:ℝ) ≤ (1/(mesh (L+(n+1)):ℝ))^b := by
  let g (n : ℕ) := logb 2 (capacity K L n) - b*(((L+n:ℕ):ℝ)+1)^3
  have ht : Tendsto (fun n ↦ L+n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) tendsto_id
  have hh : Tendsto g atTop atTop := by
    apply spare
    filter_upwards [ht.eventually (hg b hb hbg)] with n hn
    have hp := capacity_pos hK L n
    have hp' := hK (L+n)
    unfold g
    rw [capacity,Nat.cast_mul,logb_mul (by positivity) (by positivity)]
    push_cast at hn ⊢
    linarith only [hn]
  filter_upwards [hh.eventually (eventually_ge_atTop 0)] with n hn
  have hp := capacity_pos hK L n
  have hq := mesh_pos (L+(n+1))
  rw [one_div,one_div,Real.inv_rpow (by positivity)]
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  apply (logb_le_logb (by norm_num : (1:ℝ) < 2)
    (by positivity : 0 < (mesh (L+(n+1)):ℝ)^b)
    (by positivity : 0 < (capacity K L n:ℝ))).mp
  rw [logb_rpow_eq_mul_logb_of_pos (by positivity),mesh,Nat.cast_pow,Nat.cast_ofNat,logb_pow,
    logb_self_eq_one (by norm_num)]
  unfold g at hn
  push_cast at hn ⊢
  linarith only [hn]

#print axioms growth_of_gain
#print axioms Growth.cost
end
end KiwiLean.P5d.Tree
