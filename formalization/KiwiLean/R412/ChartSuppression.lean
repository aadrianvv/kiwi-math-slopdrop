import KiwiLean.R412.SideSuppression

/-!
# R412: the large directional coordinate on each comparison chart

The small chart witnessing (6) may differ from the chart on
which the comparison is tested. Their only coupling is the
shared start star. In particular no inequality between a single
directional LP variable and the base distance is assumed.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.Parts
open Threshold

variable {X E I : Type*} {D lam s b α K : ℝ} {n : E → ℕ}
  {P Q : Parts X E} {C : ∀ e : E, Chain X (n e) D} {aux : Prop}

theorem large_entry {t : ℝ} {m : E → PseudoMetricSpace X}
    (ht : 0 < t) (hb : 0 < b) (hn : (P.n:ℝ) ≤ b) (h : t ≤ P.cost m) :
    ∃ i : Fin P.n, t/b ≤ pdist (m (P.edge i)) (P.src i) (P.dst i) := by
  by_contra! hne
  rcases Nat.eq_zero_or_pos P.n with he|he
  · have : IsEmpty (Fin P.n) := by rw [he]; infer_instance
    simp [cost] at h
    exact ht.not_ge h
  have : Nonempty (Fin P.n) := ⟨⟨0,he⟩⟩
  have hu : P.cost m < ∑ _i : Fin P.n, t/b :=
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hne i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  exact ((lt_of_le_of_lt h hu).not_ge ((mul_le_mul_of_nonneg_right hn
    (div_nonneg ht.le hb.le)).trans_eq (mul_div_cancel₀ _ hb.ne')))

theorem blocked.separate (H : P.blocked C aux lam) (ha : aux → P.auxiliaryZeros C)
    (hz : P.sideZeros C) (hstart : P.sharesStart C Q)
    (M : E → Family I X) (hs : 0 ≤ s) (hl : 0 < lam) (hb : 1 ≤ b) (hk : 0 < K)
    (hscale : lam = α/(100000*b)) (hn : (Q.n:ℝ) ≤ b)
    (hsg : ∀ e, (C e).Signs) (hp : ∀ e, (C e).Payable (M e) K)
    (h : α/2 ≤ Q.cost (fun e => (C e).metric)) :
    4*clockV s lam b ≤
      Q.cost (fun e => (C e).eta (M e) hs hl (zero_lt_one.trans_le hb) K)/b := by
  have hb' := zero_lt_one.trans_le hb
  have hα : 0 < α := by
    rw [hscale] at hl
    exact (div_pos_iff_of_pos_right (by positivity : 0 < 100000*b)).mp hl
  obtain ⟨j,hj⟩ := large_entry (by positivity) hb' hn h
  rw [div_div] at hj
  have ht := (C (Q.edge j)).eta_coarse (hsg _) hs hl hb hk (hp _)
    (H.transfer hl.le ha hz hstart j) hscale hj
  refine (le_div_iff₀ hb').mpr ?_
  rw [show 4*clockV s lam b*b = 4*b*clockV s lam b by ring]
  exact ht.trans (Q.one_le_cost (fun e => (C e).eta (M e) hs hl hb' K) j)

end KiwiLean.R412.Parts
