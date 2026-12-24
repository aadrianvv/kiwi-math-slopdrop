import KiwiLean.P6b.ExactPivotLoss

/-! No internal edges, and fewer than any fixed positive multiple
of n missing edges, for all sufficiently large reciprocal contenders. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.Reciprocal Finset Filter
open scoped Topology Classical
noncomputable section

variable {H : ℝ → ℝ} {t : ℕ} {ε : ℝ}

set_option maxHeartbeats 600000 in
theorem pivot_few_missing {I : Type} [Fintype I] [LinearOrder I] [Nonempty I]
    (h : Scalar.Profile H) (ht : 1 ≤ t) (hI : Fintype.card I = t+1)
    (g : ℕ → GraphPoint) (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hg : ∀ j, Eligible (pivot t) (g j))
    (d : ∀ j, (g j).V → I) (Δ : ℕ → ℕ)
    (hm : ∀ i, Tendsto (fun j ↦ partMass (d j) i) atTop (𝓝 (pivot t)))
    (hΔ : Tendsto (fun j ↦ (Δ j : ℝ)/(g j).n) atTop (𝓝 0))
    (hc : ∀ᶠ j in atTop, ∀ u, (crossMiss (g j).graph (d j) u).card ≤ Δ j)
    (hi : ∀ᶠ j in atTop, ∀ u w, (g j).graph.Adj u w → d j u ≠ d j w) (hε : 0 < ε) :
    ∀ᶠ j in atTop, Localized (g j).graph (d j) (pivot t/2) 0 ε := by
  let x := ((t:ℝ)+1)*ε
  have hx : 0 < x := by unfold x; positivity
  let a := Real.exp (x/4)
  have ha : 1 < a := Real.one_lt_exp_iff.mpr (by positivity)
  have ha' := zero_lt_one.trans ha
  have hloss : a*a*Real.exp (-x) < 1 := by
    unfold a
    rw [← Real.exp_add,← Real.exp_add,Real.exp_lt_one_iff]
    linarith only [hx]
  obtain ⟨r,hr,hr'⟩ := exists_between hloss
  have hl := ((offset_ratio h ht ε).comp hn).const_mul (a*a)
  have hmass := tendsto_massConstant t (fun j ↦ partMass (d j)) (fun _ ↦ pivot t) hm
  rw [massConstant_uniform t hI] at hmass
  have hmc := hmass.eventually_lt_const (lt_mul_of_one_lt_left (scale_pos t) ha)
  have hn' : Tendsto (fun j ↦ ((g j).n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hvol := chamber_mass_upper (V := fun j ↦ (g j).V) (fun j ↦ (g j).graph) d
    (fun _ ↦ pivot t) Δ (fun _ ↦ pivot_pos t) hn' hm hΔ hc a ha
  have hq := (offset_tendsto t ε).comp hn
  have hs : ∀ᶠ j in atTop, ∀ i, pivot t/2 < partMass (d j) i :=
    eventually_all.mpr fun i ↦ (hm i).eventually_const_lt (half_lt_self (pivot_pos t))
  filter_upwards [hi,hvol,hmc,hs,pivot_lower ht g hn hg hr',hl.eventually_lt_const hr,
    hq.eventually_const_lt (pivot_pos t),hq.eventually_lt_const (pivot_lt_one ht)]
    with j hind hv hm' hs' hb hl' hq₁ hq₂
  have hn₀ : 0 < (g j).n := Fintype.card_pos
  have hzero := (internal_zero _ _).mpr hind
  refine ⟨fun i ↦ ((lt_div_iff₀ (Nat.cast_pos.mpr hn₀)).mp (hs' i)).le,
    hzero.le,?_,by rw [hzero,zero_mul]⟩
  by_contra! hbad
  have he := offset_entropy (g j).graph h (d j) hind (hg j).1 hbad.le hq₂.le
  have hf := factor_le_model (d j) hI h ⟨hq₁,hq₂.le⟩ ha'.le he hm'.le
  have hle : (g j).vol ≤ (a*a)*modelB t H (g j).n (offset t ε (g j).n) := by
    rw [mul_assoc]
    exact hv.trans (mul_le_mul_of_nonneg_left hf ha'.le)
  apply (hl'.trans hb).not_ge
  change (g j).vol/leading t (g j).n ≤
    (a*a)*(modelB t H (g j).n (offset t ε (g j).n)/leading t (g j).n)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hle (leading_pos t hn₀).le

theorem stable_reciprocal (h : Scalar.Profile H) (ht : 1 ≤ t) :
    Stable (pivot t) (t+1) (pivot t/2) 0 := by
  apply stable_of_sequence
  intro ε hε g hn hg
  have hx := eligible_density hn hg
  have hr := pivot_ratio h ht g hn hg
  have hd := pivot_deletion_bound h ht g hn hx hr
  let e (j : ℕ) := 1/((j:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlarge := hn.eventually (eventually_gt_atTop 2)
  have hx' (j : ℕ) : ∃ k : ℕ, j ≤ k ∧ 2 < (g k).n ∧
      DeletionBound GraphPoint.n GraphPoint.p (Reciprocal.score t H) (g k) 4 (e j) :=
    ((eventually_ge_atTop j).and (hlarge.and (hd (e j) (by unfold e; positivity)))).exists
  choose φ hφ using hx'
  have hφ' : Tendsto φ atTop atTop := by
    refine tendsto_atTop.2 fun M ↦ ?_
    filter_upwards [eventually_ge_atTop M] with j hj
    exact hj.trans (hφ j).1
  let f (j : ℕ) := g (φ j)
  have hs : Tendsto (fun j ↦ Reciprocal.score t H (f j)) atTop (𝓝 0) := by
    have hh := (hr.comp hφ').log one_ne_zero
    rw [Real.log_one] at hh
    exact hh
  have hI : Fintype.card (Fin (t+1)) = t+1 := Fintype.card_fin _
  obtain ⟨d,Δ,hm,hΔ,hc,hi⟩ := Reciprocal.graph_record_core h ht hI f (fun j ↦ (hφ j).2.1)
    e he (fun j ↦ (hφ j).2.2) (hn.comp hφ') (hx.comp hφ')
    ((hs.eventually_const_lt (show (-1:ℝ) < 0 by norm_num)).mono (fun _ hj ↦ hj.le))
  obtain ⟨j,hj⟩ := (pivot_few_missing h ht hI f (hn.comp hφ') (fun j ↦ hg (φ j))
    d Δ hm.1 hΔ hc hi hε).exists
  exact ⟨φ j,d j,hj⟩

#print axioms pivot_few_missing
#print axioms stable_reciprocal
end
end KiwiLean.P6b.Exact
