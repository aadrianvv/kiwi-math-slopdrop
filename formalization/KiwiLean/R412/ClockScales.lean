import KiwiLean.R412.DirectionalMetric

/-!
# R412: the two-net pseudometric and the specified chart scale

This is before the division by the chart size b. A remote or endpoint
comparison supplies 8 b v by the fine net. A suppressed point supplies
at least 4 b v by the coarse net. The construction also has the required
unit jumps on paired graph edges.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Threshold

def clockV (s lam b : ℝ) := s*lam / (1000*b^2)

namespace Chain

variable {X I : Type*} {n : ℕ} {D s lam b K Δ α : ℝ} (C : Chain X n D)
  {A : Family I X} {x y : X}

@[instance_reducible] def eta (A : Family I X) (hs : 0 ≤ s) (hl : 0 < lam)
    (hb : 0 < b) (K : ℝ) : PseudoMetricSpace X :=
  (C.net A hs (show 0 < lam/(10*b) by positivity) K).direction
    (C.net A hs (show 0 < 1000*lam by positivity) K)

theorem eta_step (A : Family I X) (hs : 0 < s) (hl : 0 < lam) (hb : 0 < b) (K : ℝ)
    (hd : 1 ≤ Δ) (hnorm : 1000000 * Δ ≤ C.raw.norm)
    (hg : |C.ρ x - C.ρ y| ≤ D)
    (hj : ∀ j, |C.raw.value j x - C.raw.value j y| ≤ 1/s) :
    pdist (C.eta A hs.le hl hb K) x y ≤ 1 :=
  (Net.direction_le _ _).mpr ⟨C.graph_step hs _ K A hd hnorm hg hj,
    C.graph_step hs _ K A hd hnorm hg hj⟩

theorem eta_fine (ha : C.Signs) (hs : 0 ≤ s) (hl : 0 < lam) (hb : 0 < b)
    (hk : 0 < K) (hp : C.Payable A K)
    (hg : C.ended x ∨ C.ended y ∨ 10000*D ≤ |C.ρ x - C.ρ y|)
    (hd : lam/b ≤ pdist C.metric x y) :
    8*b*clockV s lam b ≤ pdist (C.eta A hs hl hb K) x y := by
  have he : 0 < lam/(10*b) := by positivity
  let N := C.net A hs he K
  have hv : lam/(10*b) ≤ pdist C.metric x y :=
    (div_le_div_of_nonneg_left hl.le hb (by linarith)).trans hd
  have hh : ∃ j, 2*s*(lam/(10*b))/25 ≤ |N.beta j y - N.beta j x| := by
    rcases hg with hx|hy|hg
    · exact C.end_jump ha hs he hk hp hx hv
    · rw [pdist_sym] at hv
      obtain ⟨j,hj⟩ := C.end_jump ha hs he hk hp hy hv
      exact ⟨j,by rw [abs_sub_comm]; exact hj⟩
    · exact C.gap_jump hs he hk hp (by linarith [C.unit_pos]) hv
  obtain ⟨j,hj⟩ := hh
  rw [abs_sub_comm] at hj
  have ht := (Net.direction_le _ _).mp
    (show pdist (C.eta A hs hl hb K) x y ≤ pdist (C.eta A hs hl hb K) x y from le_rfl)
  exact (le_of_eq (show 8*b*clockV s lam b = 2*s*(lam/(10*b))/25 by
    unfold clockV; field_simp; ring)).trans (hj.trans (ht.1.2 j))

theorem eta_coarse (ha : C.Signs) (hs : 0 ≤ s) (hl : 0 < lam) (hb : 1 ≤ b)
    (hk : 0 < K) (hp : C.Payable A K) (hz : C.suppressed lam x)
    (hscale : lam = α/(100000*b)) (hd : α/(2*b) ≤ pdist C.metric x y) :
    4*b*clockV s lam b ≤ pdist (C.eta A hs hl (zero_lt_one.trans_le hb) K) x y := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have ht : α/(2*b) = 50000*lam := by rw [hscale]; field_simp; ring
  obtain ⟨j,hj⟩ := C.suppression_jump ha hs hl hk hp hz
    (show 1001*lam ≤ pdist C.metric x y by linarith)
  rw [abs_sub_comm] at hj
  have hu := (Net.direction_le _ _).mp
    (show pdist (C.eta A hs hl hb' K) x y ≤ pdist (C.eta A hs hl hb' K) x y from le_rfl)
  apply le_trans _ (hj.trans (hu.2.2 j))
  rw [show 4*b*clockV s lam b = s*lam/(250*b) by unfold clockV; field_simp; ring]
  apply (div_le_iff₀ (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left hb (mul_nonneg hs hl.le)
  linarith [mul_nonneg hs hl.le]

end Chain

end KiwiLean.R412.Threshold
