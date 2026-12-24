import KiwiLean.R411.CentralDecay
import KiwiLean.R411.NodeBarrier
import KiwiLean.R411.FirstNodeEnergy

/-! # The central bound (11) from the node interpolation (7)

This theorem takes the node product, its differential equation, and
the interpolation identity. All energy estimates, including location
of the first node, follow within the proof.
-/

namespace KiwiLean.R411.Central
open Set Real

variable {r : ℕ} {z : Fin (r-1) → ℝ} {K B H β c t Y : ℝ}

theorem derivative_zero {m : ℕ} {z : Fin m → ℝ}
    (hk : 0 ≤ K) (he : Equation z K B ((2*K+3)*β) 0) : deriv (Q z) 0 = -β := by
  unfold Equation width coord at he
  rw [Q_zero,zero_mul,zero_mul,zero_div,sub_zero] at he
  apply mul_left_cancel₀ (show 2*K+3 ≠ 0 by positivity)
  linarith only [he]

theorem central_theorem (hr : 3 ≤ r) (hk : 8 ≤ K) (hb : 0 < B) (hβ : 0 < β)
    (hc : 0 < c) (hH : c ≤ H) (hbc : 1 ≤ β*c) (hcB : c ≤ B)
    (hs : 4*H < B → (K+1)^2 ≤ (2*K+3)*β*H)
    (hpot : potential K B ((2*K+3)*β) c ≤ 0)
    (hz : ∀ j, 0 < z j) (hz' : ∀ j, z j ≤ 2*B)
    (i : Fin (r-1)) (hi : ∀ j, j ≠ i → z i < z j)
    (he : ∀ u, Equation z K B ((2*K+3)*β) u)
    (ht : t ∈ Icc (z i) B) (hY : Interpolates z K B r t Y) :
    |Y| ≤ envelope r B β K H (c/B) c (((2*K+3)*β)*B) ((2*β-((r-1:ℕ):ℝ)/B)/(2*K+1)) := by
  let A := (2*K+3)*β
  let δ := (2*β-((r-1:ℕ):ℝ)/B)/(2*K+1)
  have hk0 : 0 < K := by linarith
  have ha : 0 < A := by unfold A; positivity
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hu : c ≤ z i := node_barrier hk0 hb ha he hz i hi ⟨hc.le,hcB⟩ hpot
  have hi' (j : Fin (r-1)) : z i ≤ z j := by
    rcases eq_or_ne j i with rfl|hne
    · exact le_rfl
    exact (hi j hne).le
  have h0 := derivative_zero hk0.le (he 0)
  have hE := first_energy hr hz h0 i hi' hc hu (ht.1.trans ht.2) ha hβ hbc
  have hd (j : Fin (r-1)) : 0 ≤ nodeWeight z K B j :=
    div_nonneg (sub_nonneg.mpr ((div_le_iff₀ hb).mpr (hz' j)))
      (mul_nonneg (by positivity) (hz j).le)
  have ht0 : t ∈ Icc 0 B := ⟨(hz i).le.trans ht.1,ht.2⟩
  have ht1 : |coord B t| ≤ 1 := by
    obtain ⟨hl,hu'⟩ := coord_bounds hb ht0
    rwa [abs_of_nonneg hl]
  have hw : width B c ≤ width B t :=
    width_mono hb ⟨hc.le,hcB⟩ ht0 (hu.trans ht.1)
  have hw' := hc.trans_le (width_bounds hb ⟨hc.le,hcB⟩).1
  have hq := squares_upper hk0.le hb ha hz (he t) ht1 (c := c) (d := c/B) hw' hw
  have hd' : (∑ j, nodeWeight z K B j) = δ := weight_sum z hk0.le hz h0
  have hy := interpolation_estimate hr0 ht0.1 hY ha (hw'.le.trans hw) hd hd' hq
  exact hy.trans (central_decay hk hb ha hc hH hs he hu ht (by positivity) hE)

#print axioms central_theorem
end KiwiLean.R411.Central
