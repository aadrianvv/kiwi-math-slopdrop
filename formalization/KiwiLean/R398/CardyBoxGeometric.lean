import KiwiLean.R398.CardyBoxLayer

/-!
# Multiplicative decay of ordinary arm probabilities

For a fixed choice of annulus ratio K the disjoint annuli with
successive inner scales (K+2)^j a each cost a factor at most 1/2.
Independence is by site locality, not quasi-multiplicativity.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real
open scoped Topology
noncomputable section

variable {a b d e K : ℕ}

theorem boxArm_submult (c : Site) (ab : a ≤ b) (de : d ≤ e) (gap : b+1 < d) :
    (siteLaw critical).real (BoxArm c a e) ≤
      (siteLaw critical).real (BoxArm c a b) * (siteLaw critical).real (BoxArm c d e) := by
  let μ := siteLaw critical
  have sub : BoxArm c a e ⊆ BoxArm c a b ∩ BoxArm c d e := by
    rintro ω ⟨x,hx,y,hy,w⟩
    change latticeDist c x ≤ a at hx
    change ¬latticeDist c y ≤ e at hy
    refine ⟨⟨x,hx,y,?_,w⟩,⟨x,?_,y,hy,w⟩⟩
    · change ¬latticeDist c y ≤ b
      omega
    · change latticeDist c x ≤ d
      omega
  have dis : Disjoint (boxLayer c a b) (boxLayer c d e) :=
    Set.disjoint_left.mpr fun _ h h' => gap.not_ge (h'.1.trans h.2)
  apply (measureReal_mono (μ := μ) sub).trans_eq
  simp only [measureReal_def,← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal (local_independent (boxLayer.finite _ _ _)
    (boxLayer.finite _ _ _) dis
    (fun ω ν e => boxArm_local c ab (ω := ω) (ν := ν) e)
    (fun ω ν e => boxArm_local c de (ω := ω) (ν := ν) e))

theorem boxArm_geometric (hk : 1 ≤ K)
    (gap : ∀ c a b, 20 ≤ a → K*a ≤ b → (siteLaw critical).real (BoxArm c a b) ≤ 1/2)
    (c : Site) (ha : 20 ≤ a) (n : ℕ) (fits : (K+2)^n*a ≤ b) :
    (siteLaw critical).real (BoxArm c a b) ≤ (1/2:ℝ)^n := by
  induction n generalizing a with
  | zero => rw [pow_zero];exact measureReal_le_one
  | succ n ih =>
    rw [pow_succ,mul_assoc] at fits
    have le : a ≤ K*a := Nat.le_mul_of_pos_left _ hk
    have sep : K*a+1 < (K+2)*a := by rw [add_mul];omega
    have fit : (K+2)*a ≤ b := (Nat.le_mul_of_pos_left _ (by positivity)).trans fits
    rw [pow_succ']
    exact (boxArm_submult c le fit sep).trans
      (mul_le_mul (gap c _ _ ha le_rfl) (ih (by omega) fits) measureReal_nonneg (by norm_num))

end
end KiwiLean.R398.Arm
