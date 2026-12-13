import KiwiLean.P6b.TwoPartIsolates
import KiwiLean.P6b.ProbeCollision

/-! The two-color collision identity has no spread term. It therefore
retains the *exact* pressure of every returned vertex at bounded offset. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Deletion Extremes Spread Fibers Finset Filter
open scoped Topology
noncomputable section

variable {p t : ℝ} {H : ℝ → ℝ}

theorem pressure_le {x R : ℝ} (hl : 1/2 < x) (hu : x < 1)
    {n : ℕ} (hn : 0 < (n:ℝ)) {m : Bool → ℕ} (hs : ∑ i, m i = n)
    (hc : (∑ i, (m i:ℝ)^2) + 2*n*R ≤ x*(n:ℝ)^2) :
    R ≤ (largeMass 1 x-smallMass 1 x)*((m true:ℝ)-n*smallMass 1 x) := by
  let a := largeMass 1 x
  let b := smallMass 1 x
  let d := (m true:ℝ)-n*b
  obtain ⟨_,_,hsum,hcol⟩ := pair_profile hl hu
  change a+b = 1 at hsum
  change a^2+b^2 = x at hcol
  rw [Fintype.sum_bool] at hs hc
  have hs' : (m true:ℝ)+m false = n := by exact_mod_cast hs
  have hj : (m true:ℝ) = n*b+d := by unfold d; ring
  have hm : (m false:ℝ) = n*a-d := by
    linear_combination hs' - hj - (n:ℝ)*hsum
  rw [hj,hm,← hcol] at hc
  change R ≤ (a-b)*d
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*n by positivity)
  linarith only [hc,sq_nonneg d]

theorem pair_weight_limit {m : ℕ → Bool → ℕ} {N : ℕ → ℕ}
    (h : Scalar.Profile H) (hl : 1/2 < p) (hu : p < 1)
    (hn : Tendsto N atTop atTop) (hs : ∀ i, ∑ j, m i j = N i)
    (hoff : Tendsto (fun i ↦ offset p (N i) (m i true)) atTop (𝓝 t)) :
    Tendsto (fun i ↦ weightRatio 1 H (N i) (cap p (N i)) (m i)) atTop
      (𝓝 (Real.exp (-slope p*t))) := by
  have hsize (i : ℕ) : m i false + m i true = N i := by
    simpa only [Fintype.sum_bool,add_comm] using hs i
  have hh := pair_baseline (m := fun i ↦ m i false) (j := fun i ↦ m i true)
    h hl hu 0 hn ((cap_tendsto p).comp hn)
    (Eventually.of_forall fun i ↦ by rw [add_zero,hsize]) hoff
  rw [Nat.cast_zero,mul_zero,add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun i ↦ ?_)
  dsimp only [Spread.weightRatio,Function.comp_apply]
  rw [Fintype.prod_bool,hsize,Nat.cast_one,mul_comm ((m i true).factorial:ℝ)]

variable {U : Type} [Fintype U]
  {ρ σ : ℝ} {V W : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Fintype (W j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → Bool}

omit [∀ j, DecidableEq (V j)] in
theorem restored_sum (e : ∀ j, W j ⊕ U ≃ V j) (c : ∀ j, V j → Bool)
    (g : U → Bool) (j : ℕ) :
    ∑ i, restore g (baseSize (e j) (c j)) i = Fintype.card (V j) := by
  rw [restore_sum,base_total]
  exact ((Fintype.card_congr (e j)).symm.trans Fintype.card_sum).symm

theorem pressure_limit (h : Near 1 H p true ρ σ G c) (hl : 1/2 < p) (hu : p < 1)
    (e : ∀ j, W j ⊕ U ≃ V j) (g : U → Bool)
    (hi : ∀ᶠ j in atTop, ∀ x y, ((G j).comap (baseMap (e j))).Adj x y →
      c j (baseMap (e j) x) ≠ c j (baseMap (e j) y))
    {z : U → ℝ} (hz : ∀ u, Tendsto (fun j ↦ nonadjFrac (G j) (returned (e j) u))
      atTop (𝓝 (z u)))
    (hoff : Tendsto (fun j ↦ offset p (Fintype.card (V j))
      (restore g (baseSize (e j) (c j)) true)) atTop (𝓝 t)) :
    (∑ u, (z u-branchMass 1 p true (g u))) ≤ (largeMass 1 p-smallMass 1 p)*t := by
  have hc := (cap_tendsto p).comp h.order_top
  have ha : Continuous (largeMass 1) := by unfold largeMass massGap; fun_prop
  have hb : Continuous (smallMass 1) := by unfold smallMass largeMass massGap; fun_prop
  have hleft := correction_limit g ((Fintype.card U:ℝ)^2) h.order_top
    (base_masses e c h.hn h.hm) hz
  have hright := (((ha.tendsto p).comp hc).sub ((hb.tendsto p).comp hc)).mul hoff
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [h.corrected e g hi,hc.eventually_const_lt hl,hc.eventually_lt_const hu,
    h.hn.eventually (eventually_gt_atTop 0)] with j hj h₁ h₂ hn
  exact pressure_le h₁ h₂ hn (restored_sum e c g j) hj

#print axioms pressure_le
#print axioms pair_weight_limit
#print axioms pressure_limit
end
end KiwiLean.P6b.TwoPart
