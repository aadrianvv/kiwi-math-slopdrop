import KiwiLean.R406.JoinEdge

/-! If there is no exponentially small value in the outer sector,
the exterior fold reconstructs the first limit up to an imaginary
additive jump on the overlap. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling
namespace Join
variable {a d : ℝ} {P Q : ℂ → ℂ} (J : Join a d P Q)
  (nn : ∀ z ∈ lower a, 0 ≤ (P (slide π z)).re)
include J nn

lemma nonneg_upper (z : ℂ) (hz : z ∈ strip π) (zp : 0 ≤ z.im) : 0 ≤ (P z).re := by
  rcases lt_trichotomy z.im (gap a) with h|h|h
  · exact J.nonneg (show |z.im| < gap a by rwa [abs_of_nonneg zp])
  · have H := J.nonneg_line z.re
    rwa [←h,slide,Complex.re_add_im] at H
  have K := outer_point h ((le_abs_self z.im).trans_lt hz)
  simpa only [slide_back] using nn _ K

lemma nonneg_all (z : ℂ) (hz : z ∈ strip π) : 0 ≤ (P z).re := by
  rcases le_total 0 z.im with h|h
  · exact J.nonneg_upper nn z hz h
  have H := J.nonneg_upper nn (conj z) (conj_mem hz) (by rwa [Complex.conj_im,neg_nonneg])
  rwa [J.first.symm,Complex.conj_re] at H

lemma exists_positive : ∃ z ∈ lower a, 0 < (P (slide π z)).re := by
  by_contra! h
  let z := slide (-a/2) 0
  have L : z ∈ lower a := by
    simp only [z,lower,mem_inter_iff,strip,mem_ofPred_eq,slide_im,Complex.zero_im,
      zero_add,abs_lt]
    constructor
    · constructor <;> linarith [J.angle.pos]
    linarith [J.angle.pos]
  have E : ∀ᶠ w in 𝓝 (slide π z), (P w).re = 0 := by
    have H := (slide_cont (-π)).continuousAt (x := slide π z)
    have K : slide (-π) (slide π z) ∈ lower a := by simpa [slide] using L
    filter_upwards [H.eventually ((lower_open _).eventually_mem K)] with w hw
    simpa only [slide_back] using (h _ hw).antisymm (nn _ hw)
  have C := const_of_real (strip_open π) (strip_convex π) J.first.diff
    (lower_into J.angle L) E 0 (by simp [strip,pi_pos])
  have e := (congrArg Complex.re C).trans E.self_of_nhds
  rw [J.norm] at e
  exact one_ne_zero e

lemma jump : ∃ c : ℝ, ∀ z ∈ lower a,
    twins Q (gap a) z = d * P (slide π z) + c * Complex.I := by
  let G (z : ℂ) := twins Q (gap a) z - d * P (slide π z)
  have D : DifferentiableOn ℂ G (lower a) :=
    (J.exterior_diff.mono inter_subset_left).sub
      (differentiableOn_const _ |>.mul (J.first.diff.comp (slide_diff _).differentiableOn
        (fun _ hz => lower_into J.angle hz)))
  obtain ⟨z,hz,hp⟩ := J.exists_positive nn
  have C := J.first.diff.continuousOn.continuousAt
    ((strip_open π).mem_nhds (lower_into J.angle hz))
  have L := (Complex.continuous_re.continuousAt.comp (C.comp (slide_cont π).continuousAt)).eventually
    (lt_mem_nhds hp)
  have E : ∀ᶠ w in 𝓝 z, (G w).re = 0 := by
    filter_upwards [(lower_open _).eventually_mem hz,L] with w hw hp
    change 0 < (P (slide π w)).re at hp
    unfold G
    rw [Complex.sub_re,Complex.re_ofReal_mul,J.other w hw hp.ne',max_eq_left hp.le,sub_self]
  have H := const_of_real (lower_open _) (lower_convex _) D hz E
  refine ⟨(G z).im,fun w hw => ?_⟩
  have K := Complex.re_add_im (G z)
  rw [E.self_of_nhds,Complex.ofReal_zero,zero_add] at K
  rw [K,add_comm,←sub_eq_iff_eq_add]
  exact H w hw

end Join
end Scaling
end KiwiLean.R406
