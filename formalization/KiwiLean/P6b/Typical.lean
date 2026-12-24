import KiwiLean.P6b.RareHigh

/-! Uniform §1 typical-label estimate. In every linear-sized subset of
a part, having fewer than linearly many high labels costs a fixed
exponential gap relative to the reference entropy rate. -/
namespace KiwiLean.P6b.Box
open Finset KiwiLean.P6a Real
open scoped Classical
noncomputable section

theorem few_mono {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (Q : ℕ) {h h' : ℝ} (hh : h ≤ h') :
    restrictedVolume G (Few A h Q) ≤ restrictedVolume G (Few A h' Q) := by
  apply le_of_tendsto_of_tendsto' (restricted_limit G _ (few_down A h Q))
    (restricted_limit G _ (few_down A h' Q))
  intro k
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hg,hf⟩ := (mem_restricted G _).mp hz
  refine (mem_restricted G _).mpr ⟨hg,?_⟩
  unfold Few at hf ⊢
  refine le_trans (card_le_card ?_) hf
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx₁,hh.trans hx₂⟩

/-- The constants work simultaneously for all parts, all deterministic
subsets and any allowed cap Q on their number of high coordinates. In
particular, Q may be the threshold needed for greedy reinsertion. -/
theorem typical {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {v : I → ℝ} (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ θ > 0, ∃ μ > 0, ∃ δ > 0, ∃ N : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) (c : V → I), N ≤ Fintype.card V →
      (∀ j, |partMass c j - v j| ≤ δ) →
      (mismatch G.Adj (fun x y ↦ c x ≠ c y):ℝ) ≤ δ^2 * (Fintype.card V:ℝ)^2 →
      ((Fintype.card I * editRadius G c:ℕ):ℝ) ≤ μ * Fintype.card V ∧
      ∀ (i : I) (A : Finset V) (Q : ℕ), (∀ x ∈ A, c x = i) →
        η * Fintype.card V ≤ (A.card:ℝ) → (Q:ℝ) ≤ μ * Fintype.card V →
        restrictedVolume G (Few A (v i-ε) Q) ≤
          exp ((Fintype.card V:ℝ) * ((∑ j, v j * log (v j)) - θ)) := by
  obtain ⟨i₀,_,hmin⟩ := Finset.exists_min_image univ v univ_nonempty
  let e := min ε (v i₀)
  have he : 0 < e := lt_min hε (hv _)
  let θ := gain e η / 8
  have ht : 0 < θ := div_pos (gain_pos he hη) (by norm_num)
  let u := ∑ j, v j * log (v j)
  let τ := min (1/2) (θ / (2 + |u|))
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ' : τ ≤ 1/2 := min_le_left _ _
  have hcost : τ * (2-u) ≤ θ := by
    refine (mul_le_mul_of_nonneg_left (show 2-u ≤ 2+|u| by linarith [neg_le_abs u]) hτ.le).trans ?_
    exact (le_div_iff₀ (by positivity : 0 < 2+|u|)).mp (min_le_right _ _)
  let γ := τ * v i₀ / 2
  have hγ : 0 < γ := half_pos (mul_pos hτ (hv _))
  have hγ' (i : I) : 2*γ ≤ τ * v i := by
    dsimp only [γ]
    linarith only [mul_le_mul_of_nonneg_left (hmin i (mem_univ i)) hτ.le]
  obtain ⟨r,hr,M,hrec⟩ := record_count I ht
  obtain ⟨r',hr',hmask⟩ := shortMasks_exp ht
  let μ := min r (min r' (min γ (η/2)))
  have hμ : 0 < μ := lt_min hr (lt_min hr' (lt_min hγ (half_pos hη)))
  have hμr : μ ≤ r := min_le_left _ _
  have hμr' : μ ≤ r' := (min_le_right _ _).trans (min_le_left _ _)
  have hμγ : μ ≤ γ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμη : μ ≤ η/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let k := Fintype.card I
  let K := 1 + k*(k-1) + k
  have hK : 1 ≤ K := by unfold K; omega
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  let δ := μ / (K:ℝ)
  have hδ : 0 < δ := div_pos hμ hK'
  have hδ' : δ ≤ μ := div_le_self hμ.le (by exact_mod_cast hK)
  have hscale : (K:ℝ) * δ = μ := mul_div_cancel₀ _ hK'.ne'
  have hk : (k:ℝ) * δ ≤ μ := (mul_le_mul_of_nonneg_right
    (show (k:ℝ) ≤ K by exact_mod_cast (show k ≤ K by unfold K; omega)) hδ.le).trans_eq hscale
  obtain ⟨N,hN⟩ := exists_nat_gt ((Fintype.card I:ℝ)/τ)
  refine ⟨θ,ht,μ,hμ,δ,hδ,max N M,?_⟩
  intro V _ _ _ G c hn hm hedit
  have hn' : 0 ≤ (Fintype.card V:ℝ) := Nat.cast_nonneg _
  have hb (a : ℕ) (ha : a ≤ K * editRadius G c) :
      (a:ℝ) ≤ μ * Fintype.card V := by
    calc
      _ ≤ (K:ℝ) * editRadius G c := by exact_mod_cast ha
      _ ≤ K * (δ * Fintype.card V) :=
        mul_le_mul_of_nonneg_left (radius_le_of_mismatch G c hδ.le hedit) hK'.le
      _ = _ := by rw [← mul_assoc,hscale]
  constructor
  · exact hb _ (Nat.mul_le_mul_right _ (show k ≤ K by unfold K; omega))
  intro i A Q hA hA' hQ
  have hL : (budget G c:ℝ) ≤ μ * Fintype.card V := by
    apply hb
    dsimp only [budget,K,k]
    rw [add_mul,add_mul,one_mul,mul_assoc]
    exact Nat.le_add_right _ _
  have hc (j : I) : v j - γ ≤ partMass c j := by
    linarith only [(abs_le.mp (hm j)).1,hδ',hμγ]
  have hsize := enough_from_partMass G c hδ.le hedit (fun j ↦ by
    have hu := mul_le_mul_of_nonneg_right hτ' (hv j).le
    dsimp only [k] at hk
    linarith only [hk,hμγ,hγ' j,hu,hv j,hc j])
  have hk' : (Fintype.card I:ℝ) ≤ τ * Fintype.card V := by
    rw [mul_comm]
    exact (div_le_iff₀ hτ).mp (hN.le.trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)))
  have hQ' : (Q:ℝ) ≤ η * Fintype.card V / 2 := by
    linarith only [hQ,mul_le_mul_of_nonneg_right hμη hn']
  have hr₁ := hrec V _ (le_trans (le_max_right _ _) hn)
    (hL.trans (mul_le_mul_of_nonneg_right hμr hn'))
  have hr₂ := hmask V _ (hQ.trans (mul_le_mul_of_nonneg_right hμr' hn'))
  have hev : e ≤ v i := (min_le_right _ _).trans (hmin i (mem_univ i))
  refine (few_mono G A Q (sub_le_sub_left (show e ≤ ε from min_le_left _ _) _)).trans ?_
  refine (rare_high G c hsize hv hs hτ' hγ' hc
    (hL.trans (mul_le_mul_of_nonneg_right hμγ hn')) hk' he hev hA hA' hQ' hr₁ hr₂).trans ?_
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hn'
  change u + τ*(2-u) + 2*θ - gain e η ≤ u - θ
  linarith only [hcost,ht,show gain e η = 8*θ by unfold θ; ring]

#print axioms typical
end
end KiwiLean.P6b.Box
