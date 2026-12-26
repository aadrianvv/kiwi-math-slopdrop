import KiwiLean.R406.BroadAcross
import KiwiLean.R406.BroadMode

/-! Continuity at the two internal rays forces the real part to vanish
there if the signs differ, and excludes two negative signs. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Scaling

namespace Transfer
namespace Across

variable {g : ℂ → ℂ} {a : ℝ} (S : Across g a)

lemma on_border {z : ℂ} (e : |z.im| = gap a) (n : (S.P z).re ≠ 0) :
    (S.positive z ↔ S.positive 0) ∧ (S.positive z ↔ S.high) := by
  have p := S.angle.gap_pos
  have hz : z ∈ strip π := e.trans_lt (by linarith [S.angle.gap_small,pi_pos])
  let f (t : ℝ) : ℂ := t*z
  have C : Continuous f := by unfold f;fun_prop
  have H : ∀ᶠ t : ℝ in 𝓝 1, 0 < t ∧ f t ∈ strip π ∧ (S.positive z ↔ S.positive (f t)) := by
    have T : Tendsto f (𝓝 1) (𝓝 z) := by simpa [f] using C.tendsto 1
    have U := (Complex.continuous_re.tendsto _).comp
      ((S.diff.continuousOn.continuousAt ((strip_open π).mem_nhds hz)).tendsto.comp T)
    have X : ∀ᶠ t : ℝ in 𝓝 1, S.positive z ↔ S.positive (f t) := by
      rcases n.lt_or_gt with h|h
      · filter_upwards [U.eventually (gt_mem_nhds h)] with t ht
        exact iff_of_false h.not_gt (not_lt.mpr (le_of_lt ht))
      filter_upwards [U.eventually (lt_mem_nhds h)] with t ht
      exact iff_of_true h ht
    exact (show ∀ᶠ t : ℝ in 𝓝 1, 0 < t from lt_mem_nhds one_pos).and
      ((T.eventually ((strip_open π).eventually_mem hz)).and X)
  have E (t : ℝ) (tp : 0 < t) : |(f t).im| = t * gap a := by
    unfold f
    rw [Complex.im_ofReal_mul,abs_mul,abs_of_pos tp,e]
  constructor
  · obtain ⟨t,⟨tp,_,K⟩,ht⟩ := ((H.filter_mono
      (nhdsWithin_le_nhds (s := Iio (1:ℝ)))).and self_mem_nhdsWithin).exists
    exact K.trans (S.middle (show |(f t).im| < gap a by
      rw [E t tp]; exact mul_lt_of_lt_one_left p ht))
  obtain ⟨t,⟨tp,ct,K⟩,ht⟩ := ((H.filter_mono
    (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))).and self_mem_nhdsWithin).exists
  exact K.trans (S.sign ct (by rw [E t tp]; exact lt_mul_of_one_lt_left p ht))

lemma one_large : S.positive 0 ∨ S.high := by
  obtain ⟨z,hz,hp⟩ := S.pos
  rcases lt_trichotomy |z.im| (gap a) with h|h|h
  · exact Or.inl ((S.middle h).mp hp)
  · exact Or.inl ((S.on_border h hp.ne').1.mp hp)
  exact Or.inr ((S.sign hz h).mp hp)

lemma nonnegative (mid : S.positive 0) (out : S.high) (z : ℂ) (hz : z ∈ strip π) :
    0 ≤ (S.P z).re := by
  rcases lt_trichotomy |z.im| (gap a) with h|h|h
  · exact le_of_lt ((S.middle h).mpr mid)
  · by_contra! h'
    exact h'.not_ge (le_of_lt ((S.on_border h h'.ne).1.mpr mid))
  exact le_of_lt ((S.sign hz h).mpr out)

lemma mode (diff : ¬ (S.positive 0 ↔ S.high)) : Mode a S.d (reflect S.P) := by
  have M (z : ℂ) (h : |z.im| = gap a) : (S.P z).re = 0 := by
    by_contra k
    have E := S.on_border h k
    exact diff (E.1.symm.trans E.2)
  refine ⟨S.angle,S.dp,S.dq,reflect_diff S.diff,reflect_symm _,?_,?_⟩
  · intro z hz
    rw [reflect_re,two_mul]
    have K := S.cap _ (conj_mem hz)
    rw [Complex.conj_re] at K
    exact add_le_add (S.cap _ hz) K
  intro x
  have H : |(slide (gap a) x).im| = gap a := by
    rw [slide_im,Complex.ofReal_im,zero_add,abs_of_pos S.angle.gap_pos]
  rw [reflect_re,M _ H,M _ (by rw [Complex.conj_im,abs_neg,H]),add_zero]

end Across
end Transfer
end KiwiLean.R406
