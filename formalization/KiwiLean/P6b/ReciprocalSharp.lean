import KiwiLean.P6b.ReciprocalIndependent

/-! Localize a fractional violation at a reciprocal density. The
sublinear estimate uses the comparison entropy, so the compact
neighborhood is allowed to cross the branch boundary. -/
namespace KiwiLean.P6b.Reciprocal
open KiwiLean.P6a KiwiLean.P6b.Deletion Filter Real
open scoped Topology
noncomputable section

theorem tangent_continuous {t : ℕ} {H : ℝ → ℝ} {q : ℝ}
    (h : Scalar.Profile H) (ht : 1 ≤ t) (hu : q < 1/(t:ℝ)) :
    ContinuousAt (tangent t H) q := by
  rcases lt_trichotomy q (pivot t) with hl|he|hg
  · have hh : ContinuousAt (fun x : ℝ ↦
        Real.log ((t:ℝ)+1) - ((t:ℝ)+1)/2 * (x-pivot t)) q := by fun_prop
    change Tendsto (tangent t H) (𝓝 q) (𝓝 (tangent t H q))
    rw [tangent_left H hl]
    refine hh.tendsto.congr' ?_
    filter_upwards [gt_mem_nhds hl] with x hx
    exact (tangent_left H hx).symm
  · subst q
    exact (tangent_strict h ht).hasDerivAt.continuousAt
  · change Tendsto (tangent t H) (𝓝 q) (𝓝 (tangent t H q))
    rw [tangent_right H hg.le]
    refine (profile_strict h ht hg hu).hasDerivAt.continuousAt.tendsto.congr' ?_
    filter_upwards [lt_mem_nhds hg] with x hx
    exact (tangent_right H hx.le).symm

theorem graph_local_sublinear {t : ℕ} {H : ℝ → ℝ} (h : Scalar.Profile H) (ht : 1 ≤ t)
    {q ρ : ℝ} (hl : 0 < q-ρ) (hu : q+ρ < 1/(t : ℝ)) :
    LocalSublinear GraphPoint.n GraphPoint.p (score t H) q ρ := by
  intro ε hε
  by_contra! hbad
  choose g hsize hdens hscore using hbad
  have hin (j : ℕ) : (g j).p ∈ Set.Icc (q-ρ) (q+ρ) := by
    rcases abs_le.mp (hdens j) with ⟨hl',hu'⟩
    exact ⟨by linarith, by linarith⟩
  obtain ⟨p,hp,φ,hφ,hpφ⟩ := isCompact_Icc.tendsto_subseq hin
  let G (j : ℕ) := g (φ j)
  have hn : Tendsto (fun j ↦ (G j).n) atTop atTop := by
    refine tendsto_atTop.2 fun M ↦ ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop M)] with j hj
    exact hj.trans (hsize (φ j))
  have hp' : Tendsto (fun j ↦ (G j).p) atTop (𝓝 p) := hpφ
  have hlo := hl.trans_le hp.1
  have hhi := hp.2.trans_lt hu
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hp0 : 0 < p := hlo
  have hp1 : p < 1 := hhi.trans_le (div_le_one_of_le₀ ht' (by positivity))
  have hB := log_normalizer_rate (tendsto_natCast_atTop_atTop.comp hn) hp'
    (C := fun _ ↦ scale t) continuousAt_const (tangent_continuous h ht hhi)
    (scale_pos t) (α := (t:ℝ)/2)
  obtain ⟨δ,hδ,N,hN⟩ := graph_rates h hp0 hp1 (show 0 < ε/4 by positivity)
  have hδ' : p < p+δ := by linarith
  have hB' : -H p - ε/4 < -tangent t H p := by
    linarith only [hε,tangent_le_profile h t ⟨hp0,hp1.le⟩]
  obtain ⟨j,hj,hden,hjB⟩ := (show ∀ᶠ j in atTop,
      N ≤ (G j).n ∧ (G j).p < p+δ ∧ -H p-ε/4 < Real.log (graphModel t H (G j).graph)/(G j).n from by
    filter_upwards [hn.eventually (eventually_ge_atTop N),
      hp'.eventually_lt_const hδ', hB.eventually_const_lt hB'] with j hj hd hb
    exact ⟨hj,hd,hb⟩).exists
  have hrate := (hN (G j).V (G j).graph hj hden.le).1
  have hvol : Real.log (G j).vol ≤ (G j).n * (-H p + ε/4) :=
    (Real.log_le_log (G j).vol_pos hrate).trans_eq (Real.log_exp _)
  have hn₀ : (0:ℝ) < (G j).n := by exact_mod_cast (Fintype.card_pos (α:=(G j).V))
  have hC₀ := graphModel_pos t H (G j).graph
  have hs := hscore (φ j)
  change ε * (G j).n < score t H (G j) at hs
  rw [score,Real.log_div (G j).vol_pos.ne' hC₀.ne'] at hs
  have hbn := (lt_div_iff₀ hn₀).mp hjB
  nlinarith only [hvol,hs,hbn,mul_pos hε hn₀]

variable {t : ℕ} {H : ℝ → ℝ}

theorem localized_graph_records (h : Scalar.Profile H) (ht : 1 ≤ t)
    {b : ℝ} (hb : 1 < b)
    (g : ℕ → GraphPoint) (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 (pivot t)))
    (hbad : ∃ᶠ j in atTop, b ≤ (g j).vol / graphModel t H (g j).graph) :
    ∃ f : ℕ → GraphPoint, Tendsto (fun j ↦ (f j).n) atTop atTop ∧
      Tendsto (fun j ↦ (f j).p) atTop (𝓝 (pivot t)) ∧
      Tendsto (fun j ↦ score t H (f j)/(f j).n) atTop (𝓝 0) ∧
      (∀ j, Real.log b ≤ score t H (f j)) ∧
      ∀ j, DeletionBound GraphPoint.n GraphPoint.p (score t H) (f j) 4
        (1/((j:ℝ)+1)) := by
  let ρ := min (pivot t) (1/(t:ℝ)-pivot t)/2
  have hm : 0 < min (pivot t) (1/(t:ℝ)-pivot t) :=
    lt_min (pivot_pos t) (sub_pos.mpr (pivot_upper ht))
  have hρ : 0 < ρ := half_pos hm
  have hl' : 0 < pivot t-ρ := by
    dsimp [ρ]
    linarith only [hm,min_le_left (pivot t) (1/(t:ℝ)-pivot t)]
  have hu' : pivot t+ρ < 1/(t:ℝ) := by
    dsimp [ρ]
    linarith only [hm,min_le_right (pivot t) (1/(t:ℝ)-pivot t)]
  have hu₀ := graph_local_sublinear h ht hl' hu'
  have hc : 0 < Real.log b := Real.log_pos hb
  have hfreq : ∃ᶠ j in atTop, Real.log b ≤ score t H (g j) :=
    hbad.mono fun _ hj ↦ Real.log_le_log (zero_lt_one.trans hb) hj
  have hbad' := badMargin_of_frequent GraphPoint.n GraphPoint.p (score t H)
    (pivot t) g hn hp hfreq
  exact deletion_records _ _ _ _ _ hρ hu₀ hc hbad' (by norm_num)

/-- Sharp sequential upper bound for the actual graph density. -/
theorem sharp_graph_volume (h : Scalar.Profile H) (ht : 1 ≤ t)
    (g : ℕ → GraphPoint) (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 (pivot t))) :
    ∀ b : ℝ, 1 < b → ∀ᶠ j in atTop, (g j).vol / graphModel t H (g j).graph ≤ b := by
  intro b hb
  by_contra! hbad
  obtain ⟨f,hn',hp',_,hs,hr⟩ := localized_graph_records h ht hb g hn hp
    (hbad.mono fun _ hj ↦ hj.le)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hn'.eventually (eventually_gt_atTop 2))
  let F (j : ℕ) := f (j+N)
  let e (j : ℕ) := 1/((j:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hN' := tendsto_add_atTop_nat N
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have Hun := record_upper h ht F (fun j ↦ hN (j+N) (by omega))
    (e ∘ fun j ↦ j+N) (he.comp hN') (fun j ↦ hr (j+N)) (hn'.comp hN') (hp'.comp hN')
    (Eventually.of_forall (fun j ↦ hs (j+N))) a ha
  obtain ⟨j,hj⟩ := Hun.exists
  have hh := Real.exp_le_exp.mpr (hs (j+N))
  change Real.exp (Real.log b) ≤
    Real.exp (Real.log ((F j).vol / graphModel t H (F j).graph)) at hh
  rw [Real.exp_log (zero_lt_one.trans hb),
    Real.exp_log (div_pos (F j).vol_pos (graphModel_pos t H (F j).graph))] at hh
  exact hab.not_ge (hh.trans hj)

#print axioms graph_local_sublinear
#print axioms localized_graph_records
#print axioms sharp_graph_volume
end
end KiwiLean.P6b.Reciprocal
