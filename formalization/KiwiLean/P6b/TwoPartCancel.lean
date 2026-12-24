import KiwiLean.P6b.TwoPartRestore

/-! Uniform factorial cancellation for a simultaneous fiber estimate.
The missing-degree budget is fixed before the endpoint set I. The
subsequent tolerances may depend on I and its assignment g. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Spread Finset Filter Topology
open scoped Classical
noncomputable section

private theorem choose_margin {I : Type} [Fintype I] (w : I → ℝ)
    {c τ : ℝ} (hc : 0 < c) (hw : ∀ i, c ≤ w i) (hτ : 0 < τ) (M : ℝ) :
    ∃ x : ℝ, 0 < x ∧ x < c/2 ∧ ∀ r : ℝ, r ≤ 1 →
      (1+τ/2)*(M*x+r*(∏ i, (w i+x))) ≤ (r+τ)*(∏ i, (w i-2*x)) := by
  let f := fun x : ℝ ↦ (1+τ/2)*(M*x+∏ i, (w i+x)) - (1+τ)*(∏ i, (w i-2*x))
  have hf : Continuous f := by unfold f; fun_prop
  have hn : f 0 < 0 := by
    have hp : 0 < ∏ i, w i := prod_pos fun i _ ↦ hc.trans_le (hw i)
    simp only [f,mul_zero,zero_add,add_zero,sub_zero]
    nlinarith
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  have hi : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,hxc,hfx⟩ := (hpos.and ((hi.eventually_lt_const
    (show (0:ℝ) < c/2 by positivity)).and (ht.eventually_lt_const hn))).exists
  refine ⟨x,hx,hxc,?_⟩
  intro r hr
  have hl : 0 ≤ ∏ i, (w i + x) :=
    prod_nonneg fun i _ ↦ add_nonneg (hc.le.trans (hw i)) hx.le
  have hprod : (∏ i, (w i-2*x)) ≤ (1+τ/2)*(∏ i, (w i+x)) :=
    (prod_le_prod₀ (s := univ) (f := fun i ↦ w i-2*x)
      (g := fun i ↦ w i+x) (fun i _ ↦ by linarith [hw i])
      (fun i _ ↦ by linarith)).trans (le_mul_of_one_le_left hl (by linarith))
  unfold f at hfx
  linarith only [hfx,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hprod)]

theorem cancel_fiber {J : Type} [Fintype J] [LinearOrder J] [Nonempty J]
    {v : J → ℝ} {c τ : ℝ} (hc : 0 < c) (hv : ∀ j, c ≤ v j) (hs : ∑ j, v j = 1)
    (hτ : 0 < τ) :
    ∃ d : ℝ, 0 < d ∧ ∀ (I : Type) [Fintype I] (g : I → J) (M : ℝ),
    ∃ x : ℝ, 0 < x ∧ ∃ N : ℕ,
    ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
      (B : SimpleGraph W) (f : W → J) (r y : ℝ),
      N ≤ Fintype.card W → (∀ j, |partMass f j-v j| ≤ x) →
      (∀ w, ((crossMiss B f w).card:ℝ) ≤ d * Fintype.card W) →
      0 ≤ r → r ≤ 1 →
      y ≤ gridVolume B * (M*x + r*(∏ i, (v (g i)+x))) →
      y ≤ productWeight (restore g (fun j ↦ (colorPart f j).card))
        (Fintype.card W + Fintype.card I) * (r+τ) := by
  obtain ⟨d,hd,hvol⟩ := fixed_exposure J (half_pos hc) (half_pos hτ)
  refine ⟨d,hd,?_⟩
  intro I _ g M
  obtain ⟨x,hx,hxc,hm⟩ := choose_margin (fun i ↦ v (g i)) hc (fun i ↦ hv (g i)) hτ M
  obtain ⟨N,hN⟩ := exists_nat_gt ((Fintype.card I:ℝ)/x)
  refine ⟨x,hx,N,?_⟩
  intro W _ _ _ B f r y hn hmass hmiss hr hr' hy
  let n := Fintype.card W
  let m := fun j ↦ (colorPart f j).card
  have hn₀ : 0 < n := Fintype.card_pos
  have hn₁ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn₀
  have hfit : (Fintype.card I:ℝ) ≤ n*x :=
    ((div_le_iff₀ hx).mp (hN.le.trans (Nat.cast_le.mpr hn)))
  have hlo (j : J) : v j-x ≤ partMass f j := by
    linarith only [(abs_le.mp (hmass j)).1]
  have hb : gridVolume B ≤ productWeight m n * (1+τ/2) :=
    hvol B f (fun j ↦ by linarith [hv j,hlo j]) hmiss
  have hfrac (j : J) : v j-2*x ≤ (m j:ℝ)/((n:ℝ)+Fintype.card I) := by
    have hv₁ : v j ≤ 1 := (single_le_sum (f := v) (fun l _ ↦ hc.le.trans (hv l))
      (mem_univ j)).trans_eq hs
    have h₁ : (v j-x)*n ≤ (m j:ℝ) := (le_div_iff₀ hn₁).mp (hlo j)
    have h₂ := mul_le_mul_of_nonneg_right (show v j-2*x ≤ 1 by linarith)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
    rw [le_div_iff₀ (by positivity)]
    linarith only [hfit,h₁,h₂]
  have hprod : (∏ i, (v (g i)-2*x)) ≤
      ∏ i, (m (g i):ℝ)/((n:ℝ)+Fintype.card I) :=
    prod_le_prod₀ (fun i _ ↦ by linarith [hv (g i)]) (fun i _ ↦ hfrac (g i))
  have hp := weight_pos m n
  have hres := (mul_le_mul_of_nonneg_left hprod hp.le).trans (restore_lower g m hn₀)
  by_cases hu : 0 ≤ M*x+r*(∏ i, (v (g i)+x))
  · calc
      y ≤ _ := hy
      _ ≤ productWeight m n * (1+τ/2) * (M*x+r*(∏ i, (v (g i)+x))) :=
        mul_le_mul_of_nonneg_right hb hu
      _ ≤ productWeight m n * ((r+τ)*(∏ i, (v (g i)-2*x))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hm r hr') hp.le
      _ = productWeight m n * (∏ i, (v (g i)-2*x)) * (r+τ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hres (by positivity)
  · exact hy.trans ((mul_nonpos_of_nonneg_of_nonpos (gridVolume_nonneg B) (le_of_not_ge hu)).trans
      (mul_nonneg (weight_pos _ _).le (by positivity)))

#print axioms cancel_fiber
end
end KiwiLean.P6b.TwoPart
