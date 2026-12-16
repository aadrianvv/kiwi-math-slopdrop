import KiwiLean.R412.ProfileLane

/-!
# R412: the restricted one-net charge on a final ball

The bound depends only on the common upper normalization C and
lower scale e. In particular it can be summed over both nets of
each edge without choosing a common support for distinct edges.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Lane
open Threshold

variable {X I : Type*} {P : Lane X} {A : Family I X}
  {K b C e r t : ℝ} {π : PseudoMetricSpace X} {U : Finset I} {S : Finset X} {z : X}

theorem peak_le_spread {i : I} {x y : X}
    (hx : x ∈ (P.clipped A).points i) (hy : y ∈ (P.clipped A).points i) (K : ℝ) :
    (P.net A K).peak x y ≤ P.spread A K i := by
  apply (P.net A K).peak_le.mpr
  refine ⟨(abs_le_osc _ hx hy).trans (le_max_left ..),fun j => ?_⟩
  exact (abs_le_osc _ hx hy).trans ((le_peak (fun l => oscillation ((P.clipped A).points i) ((P.net A K).beta l)) (mem_univ j)).trans (le_max_right ..))

theorem Valid.density (H : P.Valid A K b π C e) (hk : 0 < K) (hb : 1 ≤ b) (he : 0 < e)
    (hr : 0 < r) (ht : r ≤ t) (hball : ∀ x ∈ S, pdist π z x ≤ 3*t)
    (hu : U ⊆ A.labels) (hh : ∀ i ∈ U, A.points i ⊆ S)
    (hc : ∀ i ∈ U, r ≤ P.spread A K i) :
    ∑ i ∈ U, A.mass i ≤ (18000000*C*b/e) * K * t / r := by
  have hC := P.raw.norm_ge.trans H.norm
  have hC' := zero_lt_one.trans_le hC
  have hb' := zero_lt_one.trans_le hb
  have ht' := hr.trans_le ht
  rcases U.eq_empty_or_nonempty with h0|hn
  · rw [h0,sum_empty]
    positivity
  let T := S ∩ P.support
  have hf (i : I) (hi : i ∈ U) : (P.clipped A).points i ⊆ T :=
    fun _ hx => mem_inter.mpr ⟨hh i hi (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
  have hne : T.Nonempty := by
    obtain ⟨i,hi⟩ := hn
    rcases spread_witness hr (hc i hi) with ⟨j,hj⟩|hj
    · exact (osc_pos_nonempty (hr.trans_le hj)).mono (hf i hi)
    · exact (osc_pos_nonempty (hr.trans_le hj)).mono (hf i hi)
  have hcmp (x : X) (hx : x ∈ T) (y : X) (hy : y ∈ T) :
      (P.net A K).comparison x y (b*(6*t)) := by
    apply H.link.compare hb'.le (mem_inter.mp hx).2 (mem_inter.mp hy).2
    have hu := pdist_tri π x z y
    rw [pdist_sym π x z] at hu
    linarith [hball x (mem_inter.mp hx).1,hball y (mem_inter.mp hy).1]
  obtain ⟨Δ,hΔ,hc₀,hspan⟩ := H.span
  have ht'' : r ≤ b*(6*t) := ht.trans ((by linarith : t ≤ 6*t).trans
    (le_mul_of_one_le_left (by positivity) hb))
  apply (P.order.profile_density (A := P.clipped A) P.hs hk hr ht'' H.budget hΔ hc₀
    (fun i hi => hspan i (hu hi)) hne hcmp hu hf
    (fun i hi => spread_witness hr (hc i hi))).trans
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left H.norm (by norm_num : (0:ℝ) ≤ 3000000)) hk.le)
        (by positivity)) (mul_pos P.order.scale_pos hr).le) ?_
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (mul_pos he hr)
    (mul_le_mul_of_nonneg_right H.scale hr.le)) ?_
  exact le_of_eq (by ring)

end KiwiLean.R412.Bump.Lane
