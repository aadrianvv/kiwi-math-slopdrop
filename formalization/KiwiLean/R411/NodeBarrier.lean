import KiwiLean.R411.CentralDynamics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The location of the first node

Multiplying the first-order momentum equation by a power of the
width gives a nondecreasing function while the potential is nonpositive
and the polynomial is nonnegative. At a first simple root the momentum
is strictly negative.
-/
noncomputable section
namespace KiwiLean.R411.Central
open Set Real

variable {m : ℕ} {z : Fin m → ℝ} {K B A t c : ℝ}

def weightedFlux (z : Fin m → ℝ) (K B t : ℝ) := width B t ^ (K/2) * flux z K B t

theorem weightedFlux_deriv (he : Equation z K B A t) (hw : 0 < width B t) :
    HasDerivAt (weightedFlux z K B)
      (width B t ^ (K/2-1) * (-(potential K B A t)*Q z t)) t := by
  have hf := (flux_deriv he).differentiableAt.hasDerivAt
  have hh := ((width_deriv B t).rpow_const (p := K/2) (Or.inl hw.ne')).mul hf
  convert hh using 1
  · rfl
  rw [show (width B t)^(K/2) = (width B t)^(K/2-1)*width B t by
    rw [← Real.rpow_add_one hw.ne',sub_add_cancel]]
  linear_combination -(width B t ^ (K/2-1)) * flux_equation he

theorem node_barrier (hk : 0 < K) (hb : 0 < B) (ha : 0 < A)
    (he : ∀ t, Equation z K B A t) (hz : ∀ j, 0 < z j) (i : Fin m)
    (hi : ∀ j, j ≠ i → z i < z j) (hc : c ∈ Icc 0 B)
    (hp : potential K B A c ≤ 0) : c ≤ z i := by
  by_contra! h
  have hu := hz i
  have hw (t : ℝ) (ht : t ∈ Ioo 0 (z i)) : 0 < width B t :=
    ht.1.trans_le (width_bounds hb ⟨ht.1.le,ht.2.le.trans (h.le.trans hc.2)⟩).1
  have hmon : MonotoneOn (weightedFlux z K B) (Icc 0 (z i)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (z i))
    · have hcont : Continuous (width B) := continuous_iff_continuousAt.mpr
        fun t => (width_deriv B t).continuousAt
      have hf : Continuous (flux z K B) := continuous_iff_continuousAt.mpr
        fun t => (flux_deriv (he t)).continuousAt
      exact ((hcont.rpow_const (p := K/2) (fun _ => Or.inr (by positivity))).mul hf).continuousOn
    · rw [interior_Icc]
      exact fun t ht => (weightedFlux_deriv (he t) (hw t ht)).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    have hq : 0 ≤ Q z t := by
      apply Finset.prod_nonneg
      intro j _
      refine sub_nonneg.mpr ((div_le_one (hz j)).mpr ?_)
      rcases eq_or_ne j i with rfl|hne
      · exact ht.2.le
      exact ht.2.le.trans (hi j hne).le
    have ht' : t ≤ c := ht.2.le.trans h.le
    have hpot : potential K B A t ≤ 0 := by
      refine le_trans ?_ hp
      unfold potential
      exact sub_le_sub (mul_le_mul_of_nonneg_left (width_mono hb ⟨ht.1.le,ht'.trans hc.2⟩ hc ht') (by positivity)) le_rfl
    rw [(weightedFlux_deriv (he t) (hw t ht)).deriv]
    exact mul_nonneg (Real.rpow_nonneg (hw t ht).le _) (mul_nonneg (neg_nonneg.mpr hpot) hq)
  have he' := hmon (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu.le
  have hh : 0 < deleted z i (z i) := by
    apply Finset.prod_pos
    intro j hj
    exact sub_pos.mpr ((div_lt_one (hz j)).mpr (hi j (Finset.mem_erase.mp hj).1))
  have hw' : 0 < width B (z i) :=
    hu.trans_le (width_bounds hb ⟨hu.le,h.le.trans hc.2⟩).1
  have hf : flux z K B (z i) < 0 := by
    rw [flux,node_split z i,node_deriv_split z i,div_self hu.ne',sub_self,zero_mul,zero_mul,
      mul_zero,add_zero,add_zero]
    exact mul_neg_of_pos_of_neg hw' (mul_neg_of_neg_of_pos (by simp [hu]) hh)
  have h0 : weightedFlux z K B 0 = 0 := by
    rw [weightedFlux,show width B 0 = 0 by simp [width],Real.zero_rpow (by positivity),zero_mul]
  rw [h0] at he'
  exact (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hw' (K/2)) hf).not_ge he'

#print axioms node_barrier
end KiwiLean.R411.Central
