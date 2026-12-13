import KiwiLean.P6b.ExactContender

/-! The two extension optimizers and any stronger graph contender
localize throughout a nonreciprocal branch with at least three classes. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.Fibers Filter
open scoped Topology Classical
noncomputable section

variable {H : ℝ → ℝ} {p : ℝ} {t : ℕ}

private theorem own_scale_two (h : Scalar.Profile H) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) (hf : prefactor t x ≤ 2*prefactor t y)
    (n : ℕ) :
    normalizer (prefactor t) H ((t:ℝ)/2) n x ≤
      2 * normalizer (prefactor t) H ((t:ℝ)/2) n y := by
  have hh := h.anti ⟨hx,hxy.trans hy⟩ ⟨hx.trans_le hxy,hy⟩ hxy
  have he : Real.exp (-(n:ℝ)*H x) ≤ Real.exp (-(n:ℝ)*H y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hh (by simp))
  have hp : 0 ≤ prefactor t y := by unfold prefactor; positivity
  unfold normalizer
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hf (by positivity)) he
    (Real.exp_pos _).le (by positivity)

set_option maxHeartbeats 650000 in
theorem stable_interior (h : Scalar.Profile H) (ht : 2 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) :
    Stable p (t+1) (smallMass t p/2) ⌈Real.exp (2*gamma t p)⌉₊ := by
  apply stable_of_sequence
  intro ε hε g hn hg
  let N (j) := (g j).n
  have hn' : Tendsto (fun j ↦ (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hx := eligible_density hn hg
  have ht' : 1 ≤ t := by omega
  obtain ⟨hp,hp'⟩ := branch_range ht' hl hu
  have hq : Tendsto (fun j ↦ cap p (N j)) atTop (𝓝 p) := (cap_tendsto p).comp hn
  let B (j) := movingB t H p (N j)
  have hB : ∀ᶠ j in atTop, 0 < B j := hn.eventually (movingB_pos H ht' hl hu)
  have hS : ∀ᶠ n in atTop, 0 < profileScale t H p n := by
    filter_upwards [movingB_pos H ht' hl hu, profileMax_lower ht' hl hu] with n hn hm
    exact mul_pos hn ((Real.exp_pos _).trans_le hm)
  obtain ⟨hplus,hminus,_⟩ := profile_limits h ht hl hu
  have ho : Saturates t p N (fun j ↦ (g j).vol / B j) := by
    intro r hr
    filter_upwards [hB, hn.eventually hS, contender_lower hn hg hS hplus hminus hr]
      with j hb hs hlower
    apply (lt_div_iff₀ hb).mpr
    refine lt_of_eq_of_lt ?_ ((lt_div_iff₀ hs).mp hlower)
    change r*profileMax t p (N j)*B j = r*(B j*profileMax t p (N j))
    ring
  let σ := Real.exp (-2*gamma t p)/2
  have hσ : 0 < σ := half_pos (Real.exp_pos _)
  have hrel : ∀ᶠ j in atTop, σ ≤ (g j).vol / B j := by
    filter_upwards [ho (1/2) (by norm_num),hn.eventually (profileMax_lower ht' hl hu)]
      with j hj hlow
    apply le_trans _ hj.le
    unfold σ
    change Real.exp (-2*gamma t p)/2 ≤ 1/2*profileMax t p (g j).n
    linarith only [hlow]
  have hscore : ∀ᶠ j in atTop, σ/2 ≤ (g j).vol / (g j).C t H := by
    have hf := ((prefactor_continuous t).tendsto p).comp hx
    have hf' := (((prefactor_continuous t).tendsto p).comp hq).const_mul 2
    have hgap := hf.eventually_lt hf' (by linarith only [prefactor_pos ht' hl hu])
    filter_upwards [hrel,hB,hgap,hx.eventually_const_lt hp,hx.eventually_const_lt hl,
      hx.eventually_lt_const hu] with j hj hj' hfj hpj hlj huj
    have hcmp : (g j).C t H ≤ 2*B j :=
      own_scale_two h hpj (hg j).1 (cap_le_one hp'.le
        (Fintype.card_pos (α := (g j).V))) hfj.le (N j)
    apply (le_div_iff₀ ((g j).C_pos (H := H) ht' hlj huj)).mpr
    calc
      _ ≤ (σ/2)*(2*B j) := mul_le_mul_of_nonneg_left hcmp (half_pos hσ).le
      _ = σ*B j := by ring
      _ ≤ _ := (le_div_iff₀ hj').mp hj
  let i₀ : Fin (t+1) := ⟨0,Nat.succ_pos t⟩
  have hI : Fintype.card (Fin (t+1)) = t+1 := Fintype.card_fin _
  have hv := branch_exponential (V := fun j ↦ (g j).V) h ht' hl hu (fun j ↦ (g j).graph)
    hn' hx (half_pos hσ) hscore
  obtain ⟨c,hm,he⟩ := branch_partitions (V := fun j ↦ (g j).V) h ht' hl hu i₀ hI
    (fun j ↦ (g j).graph) hn' hx hv
  have hnear : Near (V := fun j ↦ (g j).V) t H p i₀ (σ/2) σ (fun j ↦ (g j).graph) c :=
    ⟨hn',hx,hm,he,Eventually.of_forall (fun j ↦ (hg j).1),half_pos hσ,hscore,hσ,hrel⟩
  exact localized_some hnear h ht' hl hu hI ho hε

#print axioms stable_interior
end
end KiwiLean.P6b.Exact
