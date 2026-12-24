import KiwiLean.P6b.SpreadRestore
import KiwiLean.P6b.ColorSlots
import KiwiLean.P6b.MultipartiteAsymptotic

/-! A finite version of factorial cancellation and the fixed-error
multipartite inequality. The tolerance on missing neighbors depends
only on the number of colors, the minimum part mass and the target
error, not on the number of endpoints that will be restored. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Spread Chamber Finset Filter Topology
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem restore_lower [DecidableEq J] (g : I → J) (m : J → ℕ) {n : ℕ} (hn : 0 < n) :
    productWeight m n * (∏ i, (m (g i):ℝ) / ((n:ℝ)+Fintype.card I)) ≤
      productWeight (restore g m) (n+Fintype.card I) := by
  let k := Fintype.card I
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hnum : (∏ j, ((m j).factorial:ℝ)) * (∏ i, (m (g i):ℝ)) ≤
      ∏ j, ((restore g m j).factorial:ℝ) := by
    rw [← assigned_product g (fun j ↦ (m j:ℝ)), ← prod_mul_distrib]
    refine prod_le_prod₀ (fun j _ ↦ by positivity) (fun j _ ↦ ?_)
    have h : (m j).factorial * (m j)^assigned g j ≤ (restore g m j).factorial :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)).trans
        Nat.factorial_mul_pow_le_factorial
    exact_mod_cast h
  have hden : ((n+k).factorial:ℝ) ≤ (n.factorial:ℝ)*((n:ℝ)+k)^k := by
    have h : (n+k).factorial ≤ n.factorial*(n+k)^k := by
      rw [← Nat.factorial_mul_ascFactorial]
      exact Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add n k)
    exact_mod_cast h
  rw [productWeight,productWeight,prod_div_distrib,prod_const,card_univ,div_mul_div_comm]
  exact div_le_div₀ (prod_nonneg fun _ _ ↦ by positivity) hnum (by positivity) hden

theorem weight_pos (m : J → ℕ) (n : ℕ) : 0 < productWeight m n := by
  unfold productWeight
  exact div_pos (prod_pos (fun _ _ ↦ by positivity)) (by positivity)

private theorem parameters (k : ℕ) {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    ∃ d : ℝ, 0 < d ∧ k*d ≤ c/2 ∧
      (2*(k:ℝ)^k*(k:ℝ)^2/c)*d ≤ 1/2 ∧
      (k:ℝ)*((2*(k:ℝ)^k*(k:ℝ)^2/c)*d) ≤ τ/2 := by
  have h (z : ℝ) : Tendsto (fun d : ℝ ↦ z*d) (𝓝[>] 0) (𝓝 0) := by
    have hr : Tendsto (fun d : ℝ ↦ z*d) (𝓝 0) (𝓝 (z*0)) :=
      tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at hr
    exact hr.mono_left nhdsWithin_le_nhds
  let C := 2*(k:ℝ)^k*(k:ℝ)^2/c
  have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,h₁,h₂,h₃⟩ := (hp.and (((h k).eventually_lt_const
    (show (0:ℝ) < c/2 by positivity)).and (((h C).eventually_lt_const
      (show (0:ℝ) < 1/2 by norm_num)).and ((h (k*C)).eventually_lt_const
        (show (0:ℝ) < τ/2 by positivity))))).exists
  rw [mul_assoc] at h₃
  exact ⟨d,hd,h₁.le,h₂.le,h₃.le⟩

theorem fixed_exposure (J : Type) [Fintype J] [LinearOrder J] [Nonempty J]
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    ∃ d : ℝ, 0 < d ∧ ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
      (B : SimpleGraph W) (f : W → J),
      (∀ j, c ≤ partMass f j) →
      (∀ w, ((crossMiss B f w).card:ℝ) ≤ d * Fintype.card W) →
      gridVolume B ≤ productWeight (fun j ↦ (colorPart f j).card) (Fintype.card W) *
        (1+τ) := by
  let k := Fintype.card J
  obtain ⟨d,hd,hfit,hsmall,hτ'⟩ := parameters k hc hτ
  refine ⟨d,hd,?_⟩
  intro W _ _ _ B f hm he
  let n := Fintype.card W
  let Δ := ⌊d*n⌋₊
  let L := reserveSlots c n
  let r := exposureRate k Δ L
  have hn : 0 < n := Fintype.card_pos
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hΔ : (Δ:ℝ) ≤ d*n := Nat.floor_le (by positivity)
  have hsize (j : J) : k*Δ + L ≤ (colorPart f j).card := by
    have hf : ((k*Δ:ℕ):ℝ) ≤ c*n/2 := by
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg k)).trans
        (by rw [← mul_assoc]; convert mul_le_mul_of_nonneg_right hfit hn'.le using 1; ring)
    have hsj : c*n ≤ ((colorPart f j).card:ℝ) := (le_div_iff₀ hn').mp (hm j)
    have hfm : k*Δ ≤ (colorPart f j).card := by
      exact_mod_cast (show ((k*Δ:ℕ):ℝ) ≤ (colorPart f j).card by linarith)
    have hl : L ≤ (colorPart f j).card - k*Δ := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_sub hfm]
      linarith
    omega
  have hL : 0 < L := by
    have H : (0:ℝ) < L := lt_of_lt_of_le (by positivity) (reserve_lb c n)
    exact_mod_cast H
  have hr : r ≤ (2*(k:ℝ)^k*(k:ℝ)^2/c)*d :=
    (exposureRate_le hc k Δ hn (reserve_lb c n)).trans
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ hn').mpr hΔ) (by positivity))
  have hs : r ≤ 1/2 := hr.trans hsmall
  have hρ : r < 1 := by linarith
  have hex : (k:ℝ)*r/(1-r) ≤ τ := by
    rw [div_le_iff₀ (sub_pos.mpr hρ)]
    have hb := (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg k)).trans hτ'
    nlinarith
  have hmiss := colorSlots_missing B f Δ (fun w ↦ Nat.le_floor (he w))
  have hv := multipartite_bound (colorSlots f) hmiss hsize hL le_rfl (ρ := r) rfl hρ
  refine hv.trans ?_
  rw [productWeight,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hex)
    (prod_nonneg fun _ _ ↦ by positivity)) (by positivity)

#print axioms restore_lower
#print axioms fixed_exposure
end
end KiwiLean.P6b.TwoPart
