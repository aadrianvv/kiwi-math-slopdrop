import KiwiLean.P6b.TwoPartRegular
import KiwiLean.P6b.TwoPartNoHoles
import KiwiLean.P6b.TwoPartPairProbe

/-! The critical slope. If there are no isolates, the full integer
penalty applies. Otherwise either one same-type pair suffices, or the
uniform mixed-edge/reciprocal estimates apply to the actual residual
graph. In the reciprocal case no graph substitution is allowed. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Deletion Extremes Spread Fibers Finset Filter
open scoped Topology Classical
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] {V X : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → Bool}
  {p t ρ σ C δ d τ ξ : ℝ} {H : ℝ → ℝ} {lower : Bool} {x : ℕ → ℝ}

set_option maxHeartbeats 1300000 in
theorem residual_excluded (h : Near 1 H p true ρ σ G c) (P : Params 1 H p true C δ)
    (hprep : Prepared (smallMass 1 p) τ d) (hd : 0 < d)
    (hτ : τ < 1) (hC : 1 < (1-τ)*C)
    (e : ∀ j, X j ⊕ A ≃ V j)
    (hg : ∀ j a, c j (returned (e j) a) = false)
    (hc : ∀ᶠ j in atTop, ∀ w, ((crossMiss (G j) (c j) (baseMap (e j) w)).card:ℝ) ≤
      min δ (d/2)*Fintype.card (V j))
    (ht : ∀ a, Tendsto (fun j ↦ nonadjFrac (G j) (returned (e j) a)) atTop (𝓝 1))
    (hoff : Tendsto (fun j ↦ offset p (Fintype.card (V j))
      (colorPart (c j) true).card) atTop (𝓝 t))
    (he : Fintype.card A * smallMass 1 p = (largeMass 1 p-smallMass 1 p)*t)
    (hcomp : ∀ᶠ j in atTop, Competitor lower p (G j) (x j))
    (hξ : 0 < ξ)
    (hgap : ∀ᶠ j in atTop, C * (exponential p (Fintype.card A) t *
      reward lower p (Fintype.card (V j)) (Fintype.card A) (colorPart (c j) true).card) + ξ <
        x j / movingB 1 H p (Fintype.card (V j))) : False := by
  let N (j : ℕ) := Fintype.card (V j)
  let q := Fintype.card A
  let f (j : ℕ) := c j ∘ baseMap (e j)
  let m (j : ℕ) := (colorPart (f j) false).card
  let J (j : ℕ) := (colorPart (f j) true).card
  let R := exponential p q t
  let B (j : ℕ) := movingB 1 H p (N j)
  have hl : 1/2 < p := by simpa only [Nat.cast_one,one_add_one_eq_two] using P.hl
  have hu : p < 1 := by simpa using P.hu
  obtain ⟨hb,hba,hsum,_⟩ := pair_profile hl hu
  have hb' : smallMass 1 p ≤ 1/2 := by linarith
  have hB := h.order_top.eventually (movingB_pos H P.ht P.hl P.hu)
  have hR : 0 < R := Real.exp_pos _
  have hCp := zero_lt_one.trans P.hC
  have hv : ∀ᶠ j in atTop, x j / B j ≤ rel 1 H p (G j) := by
    filter_upwards [hcomp,hB] with j hj hj'
    exact div_le_div_of_nonneg_right hj.le hj'.le
  have hc' := hc.mono fun j hj w ↦ (hj w).trans (mul_le_mul_of_nonneg_right
    (min_le_left _ _) (Nat.cast_nonneg _))
  by_cases hq : Fintype.card A = 0
  · have ht₀ : t = 0 := by
      rw [hq,Nat.cast_zero,zero_mul] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (sub_pos.mpr hba).ne'
    rw [ht₀] at hoff
    have hall : ∀ᶠ j in atTop, ∀ w, ((crossMiss (G j) (c j) w).card:ℝ) ≤
        δ*Fintype.card (V j) := by
      filter_upwards [hc'] with j hj
      intro w
      obtain ⟨u|a,rfl⟩ := (e j).surjective w
      · exact hj u
      · exact False.elim ((Fintype.card_pos_iff.mpr ⟨a⟩).ne' hq)
    have h₀ := no_holes h P hall hoff lower hξ
    rw [hq,ht₀] at hgap
    obtain ⟨j,hj,hj',hj''⟩ := (hgap.and (hv.and h₀)).exists
    exact hj.not_ge (hj'.trans hj'')
  have hJ (j : ℕ) : (colorPart (c j) true).card = J j := by
    rw [split_size (e j) _ (fun _ ↦ false) (hg j)]
    simp [restore,assigned,J,f,baseSize]
  have hhigh : ∀ᶠ j in atTop, C * (R/2) + ξ < rel 1 H p (G j) := by
    filter_upwards [hgap,hv] with j hj hvj
    have hw : 1/2 ≤ reward lower p (N j) q (colorPart (c j) true).card :=
      (multiplier_bounds lower hb.le hb' hq _).1
    refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left ?_ hCp.le) le_rfl)
      (hj.trans_le hvj)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hw hR.le
  have hclean := clean_if_high h P e hg hc' hoff hξ hhigh
  have hreg := regular_core h e hd (hc.mono fun j hj w ↦ (hj w).trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))) ht
  have hn := core_top e h.order_top
  have hmass := (Metric.tendsto_nhds.mp (core_mass e c h.hn h.hm) d hd)
  have hsize (j : ℕ) : m j + J j + q = N j := by
    unfold m J q N
    rw [pair_color_size,restored_card (e j)]
  have hoff' : Tendsto (fun j ↦ offset p (N j) (J j)) atTop (𝓝 t) := by
    simpa only [hJ] using hoff
  have hbase : Tendsto (fun j ↦ coreFraction (m j) (J j) / B j) atTop (𝓝 R) := by
    simpa only [R,B,N,Function.comp_apply,coreFraction,movingB,Nat.cast_one,exponential] using
      (pair_baseline (m := m) (j := J) P.prof hl hu q h.order_top
        ((cap_tendsto p).comp h.order_top) (Eventually.of_forall hsize) hoff')
  have hlim := hbase.eventually_lt_const
    (show R < (1-τ)*C*R by simpa only [one_mul] using mul_lt_mul_of_pos_right hC hR)
  obtain ⟨L,hL⟩ := hprep
  obtain ⟨j,hj,⟨hc₁,hc₂⟩,⟨hreg₁,hreg₂⟩,hm,hv₁,hv₂,hv₃,hv₄,hN,hN',hN''⟩ :=
    (hgap.and (hclean.and (hreg.and (hmass.and (hlim.and (hB.and (hcomp.and (h.hcap.and
      ((hn.eventually (eventually_ge_atTop L)).and ((hn.eventually (eventually_gt_atTop 0)).and
      (h.order_top.eventually (eventually_gt_atTop 0)))))))))))).exists
  let _ : Nonempty (X j) := Fintype.card_pos_iff.mp hN'
  let _ : Nonempty (V j) := Fintype.card_pos_iff.mp hN''
  rw [hJ j] at hj
  rw [Real.dist_eq] at hm
  let w := reward lower p (N j) q (J j)
  have hw : 0 ≤ w := (reward_bounds hl hu lower _ _ _).1
  have hx : 0 ≤ x j := by
    have hpos : 0 < x j/B j :=
      (add_pos_of_nonneg_of_pos (mul_nonneg hCp.le (mul_nonneg hR.le hw)) hξ).trans hj
    simpa only [zero_mul] using ((lt_div_iff₀ hv₂).mp hpos).le
  have hres : (1-τ)*x j ≤ coreFraction (m j) (J j)*w :=
    hL (G j) (e j) (f j) p (x j) lower hq hN hm.le hreg₁ hreg₂ hc₁ hc₂ hv₄ hx hv₃
  have hupper : x j/B j ≤ C*(R*w) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hτ)
    calc
      _ = ((1-τ)*x j)/B j := (mul_div_assoc _ _ _).symm
      _ ≤ (coreFraction (m j) (J j)*w)/B j := div_le_div_of_nonneg_right hres hv₂.le
      _ = coreFraction (m j) (J j)/B j * w := by ring
      _ ≤ (1-τ)*C*R*w := mul_le_mul_of_nonneg_right hv₁.le hw
      _ = _ := by ring
  exact hj.not_ge (hupper.trans (le_add_of_nonneg_right hξ.le))

#print axioms residual_excluded
end
end KiwiLean.P6b.TwoPart
