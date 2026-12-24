import KiwiLean.P6b.SaturationCore

/-! P6b §4: near the moving cap, delete edges (not vertices) until
the remaining density slack is at most 2/n². A lower asymptotic
ratio of one forces both the own-density and cap ratios of this
new graph to converge to one. -/
namespace KiwiLean.P6b.Extremes
open KiwiLean.P6a Deletion Filter
open scoped Topology
noncomputable section

variable {H : ℝ → ℝ} {t : ℕ} {p : ℝ}

private theorem own_normalizer_le (h : Scalar.Profile H) {x q : ℝ}
    (hx : 0 < x) (hcap : x ≤ q) (hq : q ≤ 1) (hc : 0 < prefactor t q) (n : ℕ) :
    normalizer (prefactor t) H ((t : ℝ)/2) n x ≤
      prefactor t x / prefactor t q * normalizer (prefactor t) H ((t : ℝ)/2) n q := by
  have hh := h.anti ⟨hx,hcap.trans hq⟩ ⟨hx.trans_le hcap,hq⟩ hcap
  have he : Real.exp (-(n : ℝ)*H x) ≤ Real.exp (-(n : ℝ)*H q) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hh (by simp))
  have hp : 0 ≤ prefactor t x := by unfold prefactor; positivity
  unfold normalizer
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hc.ne']
  exact mul_le_mul_of_nonneg_left he (by positivity)

/-- U is the given volume at the cap, Y is the enlarged volume at the
cap, R its ratio at its own density, F the ratio of the two prefactors. -/
private theorem two_ratios {U Y R F : ℕ → ℝ}
    (hU : ∀ a : ℝ, a < 1 → ∀ᶠ j in atTop, a < U j)
    (hUY : ∀ᶠ j in atTop, U j ≤ Y j) (hYR : ∀ᶠ j in atTop, Y j ≤ R j * F j)
    (hF : Tendsto F atTop (𝓝 1))
    (hR : ∀ a : ℝ, 1 < a → ∀ᶠ j in atTop, R j ≤ a) :
    Tendsto R atTop (𝓝 1) ∧ Tendsto Y atTop (𝓝 1) := by
  have hlim : Tendsto R atTop (𝓝 1) := by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro a ha
      obtain ⟨b,hab,hb⟩ := exists_between ha
      have hh := hF.const_mul a
      rw [mul_one] at hh
      filter_upwards [hU b hb,hUY,hYR,hh.eventually_lt_const hab,
        hF.eventually_const_lt zero_lt_one] with j hj hk hl h₁ h₂
      by_contra! hbad
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hbad h₂.le))
        ((h₁.trans hj).trans_le (hk.trans hl))
    · intro a ha
      obtain ⟨b,hb,hba⟩ := exists_between ha
      exact (hR b hb).mono (fun _ hj ↦ hj.trans_lt hba)
  have hh := hlim.mul hF
  rw [mul_one] at hh
  refine ⟨hlim,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    filter_upwards [hU a ha,hUY] with j hj hk
    exact hj.trans_le hk
  · intro a ha
    filter_upwards [hYR,hh.eventually_lt_const ha] with j hj hk
    exact hj.trans_lt hk

/-- No hypothesis on the original density limit besides feasibility.
In particular the statement applies to alleged failures of a strict
envelope bound, with arbitrary vertex types and no poset restrictions. -/
theorem integer_of_cap_lower
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] [∀ j, Nonempty (V j)]
    (G : ∀ j, SimpleGraph (V j))
    (hn : Tendsto (fun j ↦ Fintype.card (V j)) atTop atTop)
    (hg : ∀ j, prob (G j) ≤ cap p (Fintype.card (V j)))
    (hsat : ∀ a : ℝ, a < 1 → ∀ᶠ j in atTop,
      a < gridVolume (G j)/movingB t H p (Fintype.card (V j))) :
    ∃ m : ℕ → ℕ, (∀ᶠ j in atTop, (Fintype.card (V j) : ℝ)*
        smallMass t (cap p (Fintype.card (V j))) ≤ m j) ∧
      Tendsto (fun j ↦ (m j : ℝ)-(Fintype.card (V j) : ℝ)*
        smallMass t (cap p (Fintype.card (V j)))) atTop (𝓝 0) := by
  classical
  let n (j : ℕ) := Fintype.card (V j)
  let q (j : ℕ) := cap p (n j)
  obtain ⟨hp,hp'⟩ := branch_range ht hl hu
  have hq1 (j : ℕ) : q j ≤ 1 := cap_le_one hp'.le (Fintype.card_pos (α:=V j))
  choose K hK using fun j ↦ saturate (G j) (hg j) (hq1 j)
  let g (j : ℕ) : GraphPoint := ⟨V j,inferInstance,inferInstance,inferInstance,K j,inferInstance⟩
  have hnR : Tendsto (fun j ↦ (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hq : Tendsto q atTop (𝓝 p) := (cap_tendsto p).comp hn
  have hstep : Tendsto (fun j ↦ (2 : ℝ)/(n j : ℝ)^2) atTop (𝓝 0) := by
    have heq : (fun j ↦ (2 : ℝ)/(n j : ℝ)^2) = (fun j ↦ (2 : ℝ)/n j/n j) := by
      funext j
      ring
    rw [heq]
    exact (hnR.const_div_atTop (2 : ℝ)).div_atTop hnR
  have hprob : Tendsto (fun j ↦ prob (K j)) atTop (𝓝 p) := by
    have hlow := hq.sub hstep
    rw [sub_zero] at hlow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hq
      (fun j ↦ (hK j).2.2) (fun j ↦ (hK j).2.1)
  have hx : Tendsto (fun j ↦ (g j).p) atTop (𝓝 p) := by
    exact hprob.congr' (Eventually.of_forall (fun j ↦ prob_eq (g j).graph))
  have hd (j : ℕ) : (g j).p ≤ q j := by
    have hh := (hK j).2.1
    rw [prob_eq] at hh
    exact hh
  let B (j : ℕ) := movingB t H p (n j)
  let F (j : ℕ) := prefactor t (g j).p / prefactor t (q j)
  let R (j : ℕ) := (g j).vol / (g j).C t H
  let Y (j : ℕ) := (g j).vol / B j
  have hB : ∀ᶠ j in atTop, 0 < B j := hn.eventually (movingB_pos H ht hl hu)
  have hF : Tendsto F atTop (𝓝 1) := by
    have h₁ := ((prefactor_continuous t).tendsto p).comp hx
    have h₂ := ((prefactor_continuous t).tendsto p).comp hq
    have hh := h₁.div h₂ (prefactor_pos ht hl hu).ne'
    rw [div_self (prefactor_pos ht hl hu).ne'] at hh
    exact hh
  have hUY : ∀ᶠ j in atTop, gridVolume (G j)/B j ≤ Y j := by
    filter_upwards [hB] with j hj
    exact div_le_div_of_nonneg_right (volume_anti (hK j).1) hj.le
  have hYR : ∀ᶠ j in atTop, Y j ≤ R j * F j := by
    filter_upwards [hB,hx.eventually_const_lt hp,hx.eventually_const_lt hl,
      hx.eventually_lt_const hu,hq.eventually_const_lt hl,hq.eventually_lt_const hu]
      with j hj hjp hjl hju hqjl hqju
    have hc := (g j).C_pos (H:=H) ht hjl hju
    have hcmp : (g j).C t H ≤ F j * B j :=
      own_normalizer_le h hjp (hd j) (hq1 j) (prefactor_pos ht hqjl hqju) (n j)
    apply (div_le_iff₀ hj).mpr
    calc
      (g j).vol = R j * (g j).C t H := (div_mul_cancel₀ _ hc.ne').symm
      _ ≤ R j * (F j * B j) :=
        mul_le_mul_of_nonneg_left hcmp (div_pos (g j).vol_pos hc).le
      _ = _ := (mul_assoc _ _ _).symm
  have hR : ∀ a : ℝ, 1 < a → ∀ᶠ j in atTop, R j ≤ a := by
    intro a ha
    have hh := sharp_graph_volume h ht hl hu V K hnR hx (a-1) (sub_pos.mpr ha)
    filter_upwards [hh,hx.eventually_const_lt hl,hx.eventually_lt_const hu] with j hj hjl hju
    rw [show 1+(a-1)=a by ring] at hj
    exact (div_le_iff₀ ((g j).C_pos (H:=H) ht hjl hju)).mpr hj
  obtain ⟨hratio,hcap⟩ := two_ratios hsat hUY hYR hF hR
  exact integer_of_saturated_graph h ht hl hu g hn hx hratio hq (Eventually.of_forall hd) hcap

#print axioms integer_of_cap_lower
end
end KiwiLean.P6b.Extremes
