import KiwiLean.R406.BroadBorder
import KiwiLean.R406.JoinFlat

/-! If all three signs were positive, the symmetrized limits would
continue through the cut. Exponentiating after killing the imaginary
jump gives a bounded holomorphic function on the cylinder. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Scaling

namespace Transfer

lemma half_conj {z : ℂ} (h : z ∈ strip (π/2)) : conj z ∈ strip (π/2) := by
  simpa [strip] using h

lemma narrow_α : OpenGap α :=
  ⟨by unfold α;linarith [pi_pos],α_lt⟩

namespace Across

variable {g : ℂ → ℂ} {a : ℝ} (S : Across g a)

lemma outside_link (out : S.high) (z : ℂ) (hz : z ∈ strip (π/2)) (ne : z.im ≠ 0) :
    (S.Q z).re = (S.P (turnback z)).re := by
  have B := turnback_bounds hz ne
  exact (S.link z hz ne).trans
    (max_eq_left (le_of_lt ((S.sign B.2 (S.angle.gap_small.trans B.1)).mpr out)))

lemma edge_link (out : S.high) {z : ℂ} (hz : z ∈ lower (π/2)) :
    (reflect S.Q z).re = (reflect S.P (slide π z)).re := by
  have L : z.im < 0 := hz.2
  have K : 0 < (conj z).im := by rwa [Complex.conj_im,neg_pos]
  rw [reflect_re,reflect_re,S.outside_link out _ hz.1 L.ne,
    S.outside_link out _ (half_conj hz.1) K.ne',turnback_high L,turnback_low K,slide_conj]

lemma jump (out : S.high) :
    ∃ c : ℝ, ∀ z ∈ lower (π/2),
      reflect S.Q z = reflect S.P (slide π z) + c * Complex.I := by
  let G (z : ℂ) := reflect S.Q z - reflect S.P (slide π z)
  have D : DifferentiableOn ℂ G (lower (π/2)) :=
    ((reflect_diff S.other).mono inter_subset_left).sub
      ((reflect_diff S.diff).comp (slide_diff _).differentiableOn
        (fun _ hz => (cut_in hz).1))
  let z := slide (-π/4) 0
  have E : ∀ᶠ w in 𝓝 z, (G w).re = 0 := by
    filter_upwards [(lower_open _).eventually_mem cut_point] with w hw
    unfold G
    rw [Complex.sub_re,S.edge_link out hw,sub_self]
  have H := const_of_real (lower_open _) (lower_convex _) D cut_point E
  refine ⟨(G z).im,fun w hw => ?_⟩
  have K := Complex.re_add_im (G z)
  rw [E.self_of_nhds,Complex.ofReal_zero,zero_add] at K
  rw [K,add_comm,←sub_eq_iff_eq_add]
  exact H w hw

lemma different : ¬ (S.positive 0 ↔ S.high) := by
  intro same
  have mid := S.one_large.elim id same.mpr
  have out := same.mp mid
  obtain ⟨c,hc⟩ := S.jump out
  obtain ⟨r,rp,hr⟩ := kill_jump c
  let A (z : ℂ) := Complex.exp (-(r:ℂ)*reflect S.P z)
  let B (z : ℂ) := Complex.exp (-(r:ℂ)*reflect S.Q z)
  have U (z : ℂ) (hz : z ∈ lower α) : A (slide π z) = B z := by
    unfold B A
    rw [hc z ⟨strip_mono α_lt.le hz.1,hz.2⟩,mul_add,Complex.exp_add,hr,mul_one]
  have C : Gluing α A B := by
    refine ⟨narrow_α,?_,?_,U,?_,?_⟩
    · exact (differentiableOn_const _ |>.mul (reflect_diff S.diff)).cexp
    · exact (differentiableOn_const _ |>.mul
        ((reflect_diff S.other).mono (strip_mono α_lt.le))).cexp
    · intro z hz hp
      have K : conj z ∈ lower α := by
        refine ⟨?_,?_⟩
        · simpa [strip] using hz
        change (conj z).im < 0
        rwa [Complex.conj_im,neg_lt_zero]
      have E := congrArg (fun w : ℂ => conj w) (U _ K)
      simp only [A,B,←Complex.exp_conj,map_mul,map_neg,Complex.conj_ofReal,←reflect_symm,
        slide_conj,starRingEnd_self_apply] at E
      exact E
    intro z hz
    unfold A
    rw [Complex.norm_exp,exp_le_one_iff,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,
      neg_nonpos,reflect_re]
    exact mul_nonneg rp.le (add_nonneg (S.nonnegative mid out _ hz)
      (S.nonnegative mid out _ (conj_mem hz)))
  have const (x : ℝ) : (S.P 0).re = (S.P x).re := by
    have E := congrArg (fun w : ℂ => ‖w‖) (C.rigid _ (real_mem x))
    simp only [A,Complex.norm_exp,exp_eq_exp,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,
      neg_inj,reflect_re,Complex.conj_ofReal,map_zero] at E
    linarith [mul_left_cancel₀ rp.ne' E]
  have T := (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot
    (by norm_num : (0:ℝ) < 1/2))).add
      (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by linarith [S.dp] : 0 < S.d)))
  have K : (S.P 0).re ≤ 0 + 0 := by
    apply ge_of_tendsto T
    exact Eventually.of_forall (fun x => (const x).trans_le (S.cap _ (real_mem x)))
  exact (not_le_of_gt mid) (by rwa [add_zero] at K)

end Across
end Transfer
end KiwiLean.R406
