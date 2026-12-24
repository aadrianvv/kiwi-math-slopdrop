import KiwiLean.P6b.ProfileComparison

/-! Numeric endgame of the lattice upper bound. The fixed-edge test
is only used for finitely many edge counts, by clipping the penalty at
a cutoff depending solely on the interior point. -/
namespace KiwiLean.P6b.Spread
open Filter
open scoped Topology
noncomputable section

private theorem relative_upper {A B F : ℕ → ℝ} {C c ε : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hε : 0 < ε)
    (hB : ∀ᶠ i in atTop, c ≤ B i)
    (hF : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, F i ≤ B i + δ)
    (hA : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, A i ≤ C*F i + δ) :
    ∀ᶠ i in atTop, A i ≤ (C+ε)*B i := by
  let δ := ε*c/(C+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ*(C+1) = ε*c := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hB,hF δ hδ,hA δ hδ] with i hi h₁ h₂
  linarith only [he,h₂,mul_le_mul_of_nonneg_left h₁ hC,mul_le_mul_of_nonneg_left hi hε.le]

variable {t : ℕ} {p d C ε R : ℝ} {N j E : ℕ → ℕ} {A : ℕ → ℝ}

theorem profile_upper_positive (ht : 1 ≤ t)
    (hl : 1/((t:ℝ)+1) < p) (hu : p < 1/(t:ℝ))
    (hN : Tendsto N atTop atTop)
    (hd : Tendsto (fun i ↦ (j i:ℝ)-target t p (N i)) atTop (𝓝 d))
    (hd₀ : 0 < d) (hC : 0 ≤ C) (hR : R ≤ Real.exp (-(gamma t p)*d))
    (hA : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, A i ≤ C*R + δ)
    (hε : 0 < ε) :
    ∀ᶠ i in atTop, A i ≤ (C+ε)*profileMax t p (N i) := by
  refine relative_upper (B := fun i ↦ profileMax t p (N i)) (F := fun _ ↦ R)
    hC (Real.exp_pos _) hε (hN.eventually (profileMax_lower ht hl hu)) ?_ hA
  intro δ hδ
  have hh := (hd.const_mul (-(gamma t p))).rexp
  filter_upwards [profile_positive_compare ht hl hu hN hd hd₀,
    hh.eventually_const_lt (sub_lt_self _ hδ)] with i hi hi'
  linarith only [hR,hi,hi']

private theorem clipped_inverse {c B x δ : ℝ} {k L : ℕ}
    (hc : 0 < c) (hB : c ≤ B) (hL : 1/c ≤ (L:ℝ)) (hδ : 0 < δ)
    (hx : 1-δ ≤ x) (hk : x/((k:ℝ)+1) ≤ B) :
    1/(((min k L:ℕ):ℝ)+1) ≤ B+δ := by
  rcases le_total k L with h|h
  · rw [min_eq_left h, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hk
    linarith only [hx,hk,mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) k)]
  · rw [min_eq_right h, div_le_iff₀ (by positivity)]
    have h₁ := (div_le_iff₀ hc).mp hL
    have h₂ : c ≤ B+δ := hB.trans (le_add_of_nonneg_right hδ.le)
    have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) L)
    linarith only [h₁,h₂,h₃,hc]

theorem profile_upper_zero (ht : 1 ≤ t)
    (hl : 1/((t:ℝ)+1) < p) (hu : p < 1/(t:ℝ))
    (hN : Tendsto N atTop atTop)
    (hd : Tendsto (fun i ↦ (j i:ℝ)-target t p (N i)) atTop (𝓝 0))
    (hC : 0 ≤ C) (he : ∀ᶠ i in atTop, penalty t p (N i) (j i) ≤ E i)
    (hA : ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      k ≤ E i → A i ≤ C/((k:ℝ)+1) + δ)
    (hε : 0 < ε) :
    ∀ᶠ i in atTop, A i ≤ (C+ε)*profileMax t p (N i) := by
  let c := Real.exp (-2*gamma t p)
  have hc : 0 < c := Real.exp_pos _
  obtain ⟨L,hL⟩ := exists_nat_gt (1/c)
  let K (i : ℕ) := min (penalty t p (N i) (j i)) L
  have hb : ∀ᶠ i in atTop, c ≤ profileMax t p (N i) :=
    hN.eventually (profileMax_lower ht hl hu)
  refine relative_upper (B := fun i ↦ profileMax t p (N i)) (F := fun i ↦ 1/((K i:ℝ)+1))
    hC hc hε hb ?_ ?_
  · intro δ hδ
    have hh := (hd.const_mul (-(gamma t p))).rexp
    rw [mul_zero,Real.exp_zero] at hh
    filter_upwards [hb,profile_offset_compare ht hl hu hN hd,
      hh.eventually_const_lt (sub_lt_self _ hδ)] with i hi hi' h₀
    exact clipped_inverse (k := penalty t p (N i) (j i)) hc hi hL.le hδ h₀.le hi'
  · intro δ hδ
    have hall : ∀ᶠ i in atTop, ∀ k : Fin (L+1),
        k.val ≤ E i → A i ≤ C/((k.val:ℝ)+1) + δ :=
      eventually_all.mpr fun k ↦ hA k.val δ hδ
    filter_upwards [hall,he] with i hi hi'
    have h₁ : K i ≤ L := min_le_right _ _
    have h₂ : K i ≤ E i := (min_le_left _ _).trans hi'
    rw [← mul_div_assoc, mul_one]
    exact hi ⟨K i,Nat.lt_succ_of_le h₁⟩ h₂

#print axioms profile_upper_positive
#print axioms profile_upper_zero
end
end KiwiLean.P6b.Spread
