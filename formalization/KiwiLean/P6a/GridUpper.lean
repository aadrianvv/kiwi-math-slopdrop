module

public import KiwiLean.P6a.Grid
public import KiwiLean.P6a.BoxProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Grid-point counts in the polynomial box cover of the clique polytope. -/

@[expose] public section
namespace KiwiLean.P6a
open Finset Filter Real Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private lemma grid_feasible {k : ℕ} (hk : 0 < k) {z : V → ℕ} (hz : z ∈ grid G k) :
    Feasible G (fun i ↦ (z i : ℝ) / k) := by
  intro S hS
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  exact_mod_cast mem_grid.mp hz S hS

/-- Rounding each endpoint down gives at most kaᵢ+1 choices at coordinate i. -/
private lemma grid_count_box {k : ℕ} (hk : 0 < k) (a : V → ℝ) (ha : ∀ i, 0 < a i) :
    ((Fintype.piFinset (fun i ↦ range (⌊a i * k⌋₊+1))).card : ℝ) ≤
      (∏ i, (a i + (k:ℝ)⁻¹)) * (k:ℝ)^(Fintype.card V) := by
  have he : (k:ℝ)^(Fintype.card V) = ∏ _i : V, (k:ℝ) := by simp
  rw [Fintype.card_piFinset, Nat.cast_prod, he, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
  rw [card_range, Nat.cast_add_one, add_mul, inv_mul_cancel₀ (by positivity : (k:ℝ) ≠ 0)]
  exact add_le_add (Nat.floor_le (mul_nonneg (ha i).le (Nat.cast_nonneg _))) le_rfl

/-- Count by summing over the cover, allowing arbitrary overlap. -/
private lemma grid_count_cover {k : ℕ} (hk : 0 < k) {A : Finset (V → ℝ)}
    (hcover : ∀ x, Feasible G x → (∀ i, 0 ≤ x i) → ∃ a ∈ A, ∀ i, x i ≤ a i)
    (hpos : ∀ a ∈ A, ∀ i, 0 < a i) :
    ((grid G k).card : ℝ) / (k:ℝ)^(Fintype.card V) ≤
      ∑ a ∈ A, ∏ i, (a i + (k:ℝ)⁻¹) := by
  let B (a : V → ℝ) := Fintype.piFinset (fun i ↦ range (⌊a i * k⌋₊+1))
  have hs : grid G k ⊆ A.biUnion B := by
    intro z hz
    obtain ⟨a,ha,hle⟩ := hcover _ (grid_feasible hk hz) (fun _ ↦ by positivity)
    refine mem_biUnion.mpr ⟨a,ha,Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
      ((div_le_iff₀ (by positivity : 0 < (k:ℝ))).mp (hle i))))
  rw [div_le_iff₀ (by positivity), sum_mul]
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum fun a ha ↦ grid_count_box hk a (hpos a ha)

/-- For a fixed finite cover the endpoint errors tend to zero.
Thus the sum of the box volumes bounds the normalized grid counts. -/
theorem gridUpper_of_cover {A : Finset (V → ℝ)} {b : ℝ}
    (hcover : ∀ x, Feasible G x → (∀ i, 0 ≤ x i) → ∃ a ∈ A, ∀ i, x i ≤ a i)
    (hpos : ∀ a ∈ A, ∀ i, 0 < a i) (hs : (∑ a ∈ A, ∏ i, a i) ≤ b) :
    GridUpper G b := by
  have hi : Tendsto (fun k : ℕ ↦ (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have ht : Tendsto (fun k : ℕ ↦ ∑ a ∈ A, ∏ i, (a i + (k:ℝ)⁻¹)) atTop
      (𝓝 (∑ a ∈ A, ∏ i, a i)) := by
    refine tendsto_finsetSum A fun a _ ↦ tendsto_finsetProd univ fun i _ ↦ ?_
    simpa only [add_zero] using (tendsto_const_nhds (x := a i)).add hi
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,ht.eventually_lt_const
    (hs.trans_lt (lt_add_of_pos_right b hε))] with k hk he
  exact (grid_count_cover hk hcover hpos).trans he.le

private lemma polynomial_exp (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^K ≤ exp ((n:ℝ)*ε) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop K hε).bound (exp_pos (-ε))
  have hn := tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually h] with n hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_pos (exp_pos _), ← exp_add] at hh
  convert hh using 2
  ring

/-- Uniform grid upper bound from the entropy profile. Half of the error
allowance absorbs the number of boxes for all sufficiently large orders. -/
theorem grid_upper {h : ℝ → ℝ} (H : Scalar.Profile h) {p ε : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V → density G ≤ p+δ →
      GridUpper G (exp ((Fintype.card V:ℝ)*(-h p + ε))) := by
  obtain ⟨δ,hδ,K,hK⟩ := box_product H hp hp' (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (polynomial_exp K (half_pos hε))
  refine ⟨δ,hδ,N,?_⟩
  intro V _ _ _ G _ hn hG
  obtain ⟨A,hcard,hcover,hbound⟩ := hK V G hG
  refine gridUpper_of_cover hcover (fun a ha ↦ (hbound a ha).1) ?_
  have hc : (A.card:ℝ) ≤ ((Fintype.card V:ℝ)+1)^K := by exact_mod_cast hcard
  refine (sum_le_card_nsmul A _ _ (fun a ha ↦ (hbound a ha).2)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hc.trans (hN _ hn)) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

end
end KiwiLean.P6a
