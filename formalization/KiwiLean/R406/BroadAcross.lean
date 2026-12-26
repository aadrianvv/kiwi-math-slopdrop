import KiwiLean.R406.BroadConnect
import KiwiLean.R406.BroadOther

/-! The two sides of the cut have the same sign. Otherwise the second
logarithm would have zero real part on an open subset and a strictly
positive real part elsewhere in its connected domain. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Scaling

namespace Transfer

def turnback (z : ℂ) := if z.im < 0 then slide π z else slide (-π) z

lemma turnback_high {z : ℂ} (h : z.im < 0) : turnback z = slide π z :=
  ite_eq_left h

lemma turnback_low {z : ℂ} (h : 0 < z.im) : turnback z = slide (-π) z :=
  ite_eq_right h.not_gt

lemma turnback_cont {z : ℂ} (h : z.im ≠ 0) : ContinuousAt turnback z := by
  rcases h.lt_or_gt with h|h
  · apply (slide_cont π).continuousAt.congr
    exact (Complex.continuous_im.continuousAt.eventually (gt_mem_nhds h)).mono
      (fun _ hw => (turnback_high hw).symm)
  apply (slide_cont (-π)).continuousAt.congr
  exact (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h)).mono
    (fun _ hw => (turnback_low hw).symm)

lemma turnback_bounds {z : ℂ} (hz : z ∈ strip (π/2)) (h : z.im ≠ 0) :
    π/2 < |(turnback z).im| ∧ |(turnback z).im| < π := by
  have H := abs_lt.mp (show |z.im| < π/2 from hz)
  rcases h.lt_or_gt with h|h
  · rw [turnback_high h,slide_im,abs_of_pos (by linarith [pi_pos] : 0 < z.im+π)]
    exact ⟨by linarith,by linarith⟩
  rw [turnback_low h,slide_im,abs_of_neg (by linarith [pi_pos] : z.im+-π < 0)]
  exact ⟨by linarith,by linarith⟩

lemma turnback_exp {z : ℂ} (h : z.im ≠ 0) :
    Complex.exp (turnback z) = -Complex.exp z := by
  rcases h.lt_or_gt with h|h
  · rw [turnback_high h,slide_exp,rot_pi,mul_neg_one]
  rw [turnback_low h,slide_exp,rot_neg,rot_pi,map_neg,map_one,mul_neg_one]

structure Across (g : ℂ → ℂ) (a : ℝ) extends Main g a where
  Q : ℂ → ℂ
  other : DifferentiableOn ℂ Q (strip (π/2))
  link : ∀ z ∈ strip (π/2), z.im ≠ 0 → (Q z).re = max (P (turnback z)).re 0

variable {g : ℂ → ℂ} {a : ℝ}

theorem Main.across (S : Main g a) : Nonempty (Across g a) := by
  obtain ⟨Q,D,H⟩ := S.right_limit
  refine ⟨⟨S,Q,D,fun z hz h => ?_⟩⟩
  have B := turnback_bounds hz h
  have V := S.opposite B.2 (S.angle.gap_small.trans B.1).ne'
  simp only [value,turnback_exp h,neg_mul_neg] at V
  exact tendsto_nhds_unique (H _ hz) V

namespace Across
variable (S : Across g a)

lemma vanishing {z : ℂ} (hz : z ∈ strip (π/2)) (h : z.im ≠ 0)
    (neg : ¬ S.positive (turnback z)) : ∀ w ∈ strip (π/2), (S.Q w).re = 0 := by
  have B := turnback_bounds hz h
  have K : (S.P (turnback z)).re < 0 :=
    (le_of_not_gt neg).lt_of_ne (S.no_zero B.2 (S.angle.gap_small.trans B.1).ne')
  have C := S.diff.continuousOn.continuousAt ((strip_open π).mem_nhds B.2)
  have L := (Complex.continuous_re.continuousAt.comp (C.comp (turnback_cont h))).eventually
    (gt_mem_nhds K)
  have E : ∀ᶠ w in 𝓝 z, (S.Q w).re = 0 := by
    filter_upwards [L,(strip_open _).eventually_mem hz,
      Complex.continuous_im.continuousAt.eventually_ne h] with w hw iw nw
    change (S.P (turnback w)).re < 0 at hw
    rw [S.link _ iw nw,max_eq_right (le_of_lt hw)]
  have U := const_of_real (strip_open _) (strip_convex _) S.other hz E
  exact fun _ hw => (congrArg Complex.re (U _ hw)).trans E.self_of_nhds

lemma same_cut {z w : ℂ} (hz : z ∈ strip (π/2)) (h : z.im ≠ 0)
    (hw : w ∈ strip (π/2)) (k : w.im ≠ 0) :
    S.positive (turnback z) ↔ S.positive (turnback w) := by
  constructor
  · intro p
    by_contra n
    have H := S.vanishing hw k n z hz
    rw [S.link _ hz h,max_eq_left (le_of_lt p)] at H
    exact (ne_of_gt p) H
  intro p
  by_contra n
  have H := S.vanishing hz h n w hw
  rw [S.link _ hw k,max_eq_left (le_of_lt p)] at H
  exact (ne_of_gt p) H

def high (S : Across g a) := S.positive (turnback (slide (-π/4) 0))

lemma sign {z : ℂ} (hz : z ∈ strip π) (ext : gap a < |z.im|) :
    S.positive z ↔ S.high := by
  have K := abs_lt.mp (show |z.im| < π from hz)
  let w := slide (-π/4) 0
  have W : w ∈ strip (π/2) := cut_point.1
  have N : w.im < 0 := cut_point.2
  have Y := cut_in cut_point
  have H : gap a < (turnback w).im ∧ (turnback w).im < π := by
    rw [turnback_high N]
    exact ⟨S.angle.gap_small.trans Y.2,(le_abs_self _).trans_lt Y.1⟩
  rcases le_total 0 z.im with l|l
  · rw [abs_of_nonneg l] at ext
    exact S.top ⟨ext,K.2⟩ H
  rw [abs_of_nonpos l] at ext
  have Z : conj w ∈ strip (π/2) := by simpa [strip] using W
  have M : 0 < (conj w).im := by rwa [Complex.conj_im,neg_pos]
  have A : -π < (turnback (conj w)).im ∧ (turnback (conj w)).im < -gap a := by
    rw [turnback_low M,slide_im,Complex.conj_im]
    rw [turnback_high N,slide_im] at H
    constructor <;> linarith
  exact (S.bottom ⟨K.1,by linarith⟩ A).trans (S.same_cut Z M.ne' W N.ne)

end Across
end Transfer
end KiwiLean.R406
