import KiwiLean.P6b.TwoPartObjective

/-! A violation of the finite maximum gives a uniform strict gap at
the limiting offset, even though its integer burden may not converge. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Deletion Extremes Finset Filter
open scoped Topology
noncomputable section

def reward (lower : Bool) (p : ℝ) (n q j : ℕ) :=
  multiplier lower (smallMass 1 p) q (burden p n q j)

variable {C ε p t : ℝ} {lower : Bool} {N J : ℕ → ℕ} {r : ℕ → ℝ} {q : ℕ}

theorem reward_bounds (hl : 1/2 < p) (hu : p < 1) (lower : Bool) (n q j : ℕ) :
    0 ≤ reward lower p n q j ∧ reward lower p n q j ≤ 1 := by
  obtain ⟨hb,hba,hs,_⟩ := pair_profile hl hu
  by_cases hq : q = 0
  · rw [reward,hq,multiplier_no_holes]
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by simp)⟩
  · obtain ⟨h₁,h₂⟩ := multiplier_bounds lower hb.le (by linarith) hq (burden p n q j)
    exact ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans h₁,h₂⟩

theorem objective_gap (hl : 1/2 < p) (hu : p < 1) (hC : 1 < C) (hC' : C < 1+ε)
    (hn : Tendsto N atTop atTop)
    (hbad : ∀ᶠ i in atTop, (1+ε)*best lower p (N i) < r i)
    (hc : ∀ᶠ i in atTop, (q,J i) ∈ candidates p (displacementCap p) (isolateCap p) (N i))
    (hoff : Tendsto (fun i ↦ offset p (N i) (J i)) atTop (𝓝 t)) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ i in atTop,
      C * (exponential p q t * reward lower p (N i) q (J i)) + ξ < r i := by
  let ξ := (1+ε-C)*Real.exp (-slope p)/2
  have hd := sub_pos.mpr hC'
  have hξ : 0 < ξ := by unfold ξ; positivity
  have ht : Tendsto (fun i ↦ C * exponential p q (offset p (N i) (J i))) atTop
      (𝓝 (C * exponential p q t)) :=
    ((show Continuous (fun x ↦ C * exponential p q x) by unfold exponential; fun_prop).tendsto t).comp hoff
  refine ⟨ξ,hξ,?_⟩
  filter_upwards [hbad,hc,hn.eventually (best_lower lower hl hu),
    ht.eventually_const_lt (sub_lt_self _ hξ)] with i hi hcan hlow he
  let w := reward lower p (N i) q (J i)
  let R := exponential p q t
  let S := exponential p q (offset p (N i) (J i))
  have h₁ : S*w ≤ best lower p (N i) := candidate_le lower hcan
  have hw : 0 ≤ w ∧ w ≤ 1 := reward_bounds hl hu lower _ _ _
  have h₂ : (C*R-ξ)*w ≤ C*S*w := mul_le_mul_of_nonneg_right he.le hw.1
  have h₃ : 2*ξ ≤ (1+ε-C)*best lower p (N i) := by
    unfold ξ
    linarith only [mul_le_mul_of_nonneg_left hlow hd.le]
  change C*(R*w)+ξ < r i
  apply lt_of_le_of_lt _ hi
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hC.le),
    mul_le_mul_of_nonneg_left hw.2 hξ.le]

#print axioms reward_bounds
#print axioms objective_gap
end
end KiwiLean.P6b.TwoPart
