import KiwiLean.P6b.ProfileOffsets
import KiwiLean.P6b.LocalScore

/-! Any violation of the uniform lattice envelope yields a sequence
near the moving cap, with graph ratios bounded below positively at
both the cap and the actual graph density. No prior density assumption
on the competitors is needed. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion Filter
open scoped Topology Classical
noncomputable section

variable {H : ℝ → ℝ} {p ε : ℝ} {t : ℕ}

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

theorem profile_counterexample (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hε : 0 < ε)
    (hb : ¬∀ᶠ n in atTop, Envelope n (cap p n) ((1+ε)*profileMax t p n*movingB t H p n)) :
    ∃ (g : ℕ → GraphPoint) (ρ : ℝ), 0 < ρ ∧
      Tendsto (fun j ↦ ((g j).n:ℝ)) atTop atTop ∧
      Tendsto (fun j ↦ (g j).p) atTop (𝓝 p) ∧
      (∀ j, (g j).p ≤ cap p (g j).n) ∧
      (∀ᶠ j in atTop, ρ ≤ (g j).vol / (g j).C t H) ∧
      (∀ᶠ j in atTop, ρ ≤ (g j).vol / movingB t H p (g j).n) ∧
      ∀ᶠ j in atTop, (1+ε)*profileMax t p (g j).n < (g j).vol / movingB t H p (g j).n := by
  have hex : ∀ i : ℕ, ∃ X : GraphPoint, i < X.n ∧ prob X.graph ≤ cap p X.n ∧
      (1+ε)*profileMax t p X.n*movingB t H p X.n < X.vol := by
    intro i
    by_contra! hno
    apply hb
    filter_upwards [eventually_gt_atTop i] with n hn
    intro V fin dec inh G hcard hg
    subst n
    exact hno ⟨V,fin,dec,inh,G,inferInstance⟩ hn hg
  choose X hX using hex
  let N (j) := (X j).n
  have hn : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun M ↦ ?_
    filter_upwards [eventually_ge_atTop M] with j hj
    exact hj.trans (hX j).1.le
  have hn' : Tendsto (fun j ↦ (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  obtain ⟨hp,hp'⟩ := branch_range ht hl hu
  have hq₁ (j : ℕ) : cap p (N j) ≤ 1 :=
    cap_le_one hp'.le (Fintype.card_pos (α := (X j).V))
  choose K hK using fun j ↦ saturate (X j).graph (hX j).2.1 (hq₁ j)
  let g (j : ℕ) : GraphPoint :=
    ⟨(X j).V,inferInstance,inferInstance,inferInstance,K j,inferInstance⟩
  have hq : Tendsto (fun j ↦ cap p (N j)) atTop (𝓝 p) := (cap_tendsto p).comp hn
  have hstep : Tendsto (fun j ↦ (2:ℝ)/(N j:ℝ)^2) atTop (𝓝 0) := by
    have heq : (fun j ↦ (2:ℝ)/(N j:ℝ)^2) = (fun j ↦ (2:ℝ)/N j/N j) := by
      funext j
      ring
    rw [heq]
    exact (hn'.const_div_atTop (2:ℝ)).div_atTop hn'
  have hprob : Tendsto (fun j ↦ prob (K j)) atTop (𝓝 p) := by
    have hh := hq.sub hstep
    rw [sub_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh hq
      (fun j ↦ (hK j).2.2) (fun j ↦ (hK j).2.1)
  have hx : Tendsto (fun j ↦ (g j).p) atTop (𝓝 p) :=
    hprob.congr' (Eventually.of_forall (fun j ↦ prob_eq (g j).graph))
  have hcap (j : ℕ) : (g j).p ≤ cap p (N j) :=
    (prob_eq (g j).graph).symm.trans_le (hK j).2.1
  let B (j) := movingB t H p (N j)
  have hB : ∀ᶠ j in atTop, 0 < B j := hn.eventually (movingB_pos H ht hl hu)
  have hbad : ∀ᶠ j in atTop, (1+ε)*profileMax t p (N j) < (g j).vol / B j := by
    filter_upwards [hB] with j hj
    exact (lt_div_iff₀ hj).mpr ((hX j).2.2.trans_le (volume_anti (hK j).1))
  let r := Real.exp (-2*gamma t p)
  have hr : 0 < r := Real.exp_pos _
  have hrel : ∀ᶠ j in atTop, r ≤ (g j).vol / B j := by
    filter_upwards [hbad,hn.eventually (profileMax_lower ht hl hu)] with j hj hlow
    exact le_trans hlow ((le_mul_of_one_le_left (hr.le.trans hlow)
      (le_add_of_nonneg_right hε.le)).trans hj.le)
  refine ⟨g,r/2,half_pos hr,hn',hx,hcap,?_,hrel.mono (fun _ hj ↦
    (half_le_self hr.le).trans hj),hbad⟩
  have hf := ((prefactor_continuous t).tendsto p).comp hx
  have hf' := (((prefactor_continuous t).tendsto p).comp hq).const_mul 2
  have hgap := hf.eventually_lt hf' (by linarith only [prefactor_pos ht hl hu])
  filter_upwards [hrel,hB,hgap,hx.eventually_const_lt hp,hx.eventually_const_lt hl,
    hx.eventually_lt_const hu] with j hj hj' hfj hpj hlj huj
  have hcmp : (g j).C t H ≤ 2*B j :=
    own_scale_two h hpj (hcap j) (hq₁ j) hfj.le (N j)
  apply (le_div_iff₀ ((g j).C_pos (H := H) ht hlj huj)).mpr
  calc
    _ ≤ (r/2)*(2*B j) := mul_le_mul_of_nonneg_left hcmp (half_pos hr).le
    _ = r*B j := by ring
    _ ≤ _ := (le_div_iff₀ hj').mp hj

#print axioms profile_counterexample
end
end KiwiLean.P6b.Spread
