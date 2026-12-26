import KiwiLean.S0003.NewtonExpansion

/-! A lower semicontinuous nonnegative correction captures the
first-order change of energy. It vanishes on the diagonal, where
the original Newtonian kernel is infinite. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal

variable {d : ℕ}

def beta (d : ℕ) := (d:ℝ)-2

lemma beta_pos (hd : 3 ≤ d) : 0 < beta d := by
  have H : (3:ℝ) ≤ d := by exact_mod_cast hd
  unfold beta
  linarith

def correction (v : Space d → Space d) (M : ℝ) (p : Space d × Space d) :=
  ENNReal.ofReal ((M + stretch v p.1 p.2) * ‖p.1-p.2‖ ^ (-beta d))

lemma correction_lsc (hd : 3 ≤ d) {v : Space d → Space d} (c : Continuous v) (M : ℝ) :
    LowerSemicontinuous (correction v M) := by
  intro p
  by_cases e : p.1 = p.2
  · have E : correction v M p = 0 := by
      simp [correction,e,Real.zero_rpow (neg_ne_zero.mpr (beta_pos hd).ne')]
    intro a ha
    rw [E] at ha
    exact (not_lt_of_ge bot_le ha).elim
  have N : ‖p.1-p.2‖ ≠ 0 := (norm_sub_pos_iff.mpr e).ne'
  have H : ContinuousAt (fun z : Space d × Space d => stretch v z.1 z.2) p :=
    (((continuous_fst.sub continuous_snd).inner
      ((c.comp continuous_fst).sub (c.comp continuous_snd))).continuousAt).div
      ((continuous_fst.sub continuous_snd).norm.continuousAt.pow 2) (pow_ne_zero 2 N)
  have C : ContinuousAt (correction v M) p := by
    refine ENNReal.continuous_ofReal.continuousAt.comp (f := fun z : Space d × Space d =>
      (M + stretch v z.1 z.2) * ‖z.1-z.2‖ ^ (-beta d)) ?_
    exact (continuousAt_const.add H).mul ((continuous_fst.sub continuous_snd).norm.continuousAt.rpow_const
      (Or.inl N))
  exact C.lowerSemicontinuousAt

lemma weight_real {x y : Space d} (e : x ≠ y) :
    weight x y = ENNReal.ofReal (‖x-y‖ ^ (-beta d)) := by
  rw [weight,show 2-(d:ℝ) = -beta d by unfold beta;ring,ENNReal.ofReal_rpow_of_pos
    (norm_sub_pos_iff.mpr e)]

theorem displaced_weight (hd : 3 ≤ d) {M ε : ℝ} (mp : 0 < M) (ep : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ (v : Space d → Space d) (x y : Space d),
      ‖v x-v y‖ ≤ M*‖x-y‖ →
      weight (shift v δ x) (shift v δ y) +
          ENNReal.ofReal (δ*beta d) * correction v M (x,y) ≤
        ENNReal.ofReal (1 + δ*(beta d*M+ε)) * weight x y := by
  have b := beta_pos hd
  filter_upwards [power_expansion mp ep (beta d),self_mem_nhdsWithin] with δ U h
  have dp : 0 < δ := h
  intro v x y L
  by_cases e : x = y
  · have H : weight x y = ∞ := by
      rw [weight,e,sub_self,norm_zero,ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_neg (show 2-(d:ℝ) < 0 by unfold beta at b;linarith)]
    rw [H,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have q := stretch_bound mp.le L
  have N := norm_sub_pos_iff.mpr e
  obtain ⟨P,Q⟩ := U _ q
  have X := shift_lower v δ e
  have W := (mul_pos P N).trans_le X
  have G := rpow_le_rpow_of_nonpos (mul_pos P N) X (neg_nonpos.mpr b.le)
  rw [mul_rpow P.le N.le] at G
  have Z : 0 ≤ M + stretch v x y := by linarith [(abs_le.mp q).1]
  rw [weight_real (norm_sub_pos_iff.mp W),weight_real e,correction,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only
  linarith [mul_le_mul_of_nonneg_right Q (rpow_nonneg N.le (-beta d))]

end Newton
end KiwiLean.S0003
