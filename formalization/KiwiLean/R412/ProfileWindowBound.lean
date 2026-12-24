import KiwiLean.R412.FullTransition

/-!
# R412: the complete one-net profile charge in §5

For labels witnessed by an individual or a normalized profile, this
is the desired constant times K t / R. The varying-profile counts,
threshold load bounds, unwrapping and exceptional weight are all
proved rather than supplied. The remaining geometric inputs concern
the anchor data, raw LP constraints, quotient comparisons and the
coarse span of each label.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Threshold.AnchorOrder

variable {X J I : Type*} [Fintype J] {W : RawNet X J} {D ε s K t R : ℝ} (H : AnchorOrder W D ε)
  {A : Family I X} {S : Finset X} {U : Finset I}

include H in
theorem window_count (hs : 0 < s) (hk : 0 < K) (ht : 0 ≤ t)
    (hb : ∀ j, ∑ i ∈ A.labels, A.mass i * oscillation (A.points i) (W.value j) ≤ 2*K) :
    (A.net W hs.le H.scale_pos K).Counted S t (3232 + 4*t*W.norm/(9*s*ε/50)) := by
  intro T _ hg
  have he := H.scale_pos
  rcases T.eq_empty_or_nonempty with h|h
  · have hh : 0 < W.norm := zero_lt_one.trans_le W.norm_ge
    have hz : (A.net W hs.le H.scale_pos K).varying T = ∅ := by simp [h,Net.varying,oscillation]
    rw [hz,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨x,hx,hl⟩ := T.exists_min_image H.ρ h
  obtain ⟨y,hy,hr⟩ := T.exists_max_image H.ρ h
  have hh := H.exterior_count (A := A) (hs := hs.le) (he := H.scale_pos) (K := K) hl hr
    (fun F _ => H.center_count hs H.scale_pos hk ht hb hx hy hg F)
  linarith

theorem charge_arithmetic {C : ℝ} (hs : 0 < s) (he : 0 < ε) (hk : 0 < K)
    (hr : 0 < R) (ht : R ≤ t) (hC : 1 ≤ C) :
    200*K/ε + 2*(3232 + 4*t*C/(9*s*ε/50)) *
        (100*K/ε * min (4*C*t) (s*ε/5)) / R ≤
      3000000 * C * K * t / (ε * R) := by
  let m := min (4*C*t) (s*ε/5)
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hp := hr.trans_le ht
  have hl : (3232 + 4*t*C/(9*s*ε/50))*m ≤ 13000*C*t := by
    rw [add_mul]
    have h1 := mul_le_mul_of_nonneg_left (show m ≤ 4*C*t from min_le_left ..)
      (by norm_num : (0:ℝ) ≤ 3232)
    have h2 := mul_le_mul_of_nonneg_left (show m ≤ s*ε/5 from min_le_right ..)
      (by positivity : 0 ≤ 4*t*C/(9*s*ε/50))
    rw [show 4*t*C/(9*s*ε/50) * (s*ε/5) = 40*C*t/9 by field_simp; ring] at h2
    linarith [mul_pos hc hp]
  have hhi := mul_le_mul_of_nonneg_left hl hk.le
  have htr := mul_le_mul_of_nonneg_left
    (ht.trans (show t ≤ C*t by simpa using mul_le_mul_of_nonneg_right hC hp.le)) hk.le
  change 200*K/ε + 2*(3232 + 4*t*C/(9*s*ε/50)) * (100*K/ε * m) / R ≤ _
  rw [div_mul_eq_div_div]
  apply (le_div_iff₀ hr).mpr
  rw [add_mul,div_mul_cancel₀ _ hr.ne']
  have hrewrite (A : ℝ) : 200*K/ε*R + 2*A*(100*K/ε*m) =
      (200*K*R + 200*K*(A*m))/ε := by ring
  rw [hrewrite]
  apply div_le_div_of_nonneg_right _ he.le
  linarith [mul_pos hk (mul_pos hc hp)]

theorem profile_density (hs : 0 < s) (hk : 0 < K) (hr : 0 < R) (ht : R ≤ t)
    (hb : ∀ j, ∑ i ∈ A.labels, A.mass i * oscillation (A.points i) (W.value j) ≤ 2*K)
    {Δ : ℝ} (hd : 1 ≤ Δ) (hnorm : 1000000 * Δ ≤ W.norm)
    (hspan : ∀ i ∈ U, ∀ x ∈ A.points i, ∀ y ∈ A.points i, H.ρ y - H.ρ x ≤ 200*Δ*D)
    (hn : S.Nonempty)
    (hball : ∀ x ∈ S, ∀ y ∈ S, (A.net W hs.le H.scale_pos K).comparison x y t)
    (hu : U ⊆ A.labels) (hh : ∀ i ∈ U, A.points i ⊆ S)
    (hc : ∀ i ∈ U, (∃ j, R ≤ oscillation (A.points i) ((A.net W hs.le H.scale_pos K).beta j)) ∨
      R ≤ oscillation (A.points i) (A.net W hs.le H.scale_pos K).gamma) :
    ∑ i ∈ U, A.mass i ≤ 3000000 * W.norm * K * t / (ε * R) := by
  have ht' := hr.le.trans ht
  apply le_trans _ (charge_arithmetic hs H.scale_pos hk hr ht W.norm_ge)
  apply A.profile_charge W hs.le H.scale_pos hk.le hr ht' hn hball (H.window_count hs hk ht' hb) hu hh
  intro i hi
  exact (hc i hi).imp_right fun hg =>
    ⟨hg,H.label_count A hs.le H.scale_pos K hd hnorm (hspan i hi)⟩

end KiwiLean.R412.Threshold.AnchorOrder
