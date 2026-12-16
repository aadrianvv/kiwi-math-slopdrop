import KiwiLean.R412.GuardShield

/-!
# R412: actual reports always pass the deterministic grid guard

The per-radius density checks use the measured terminal label
diameters of this report. Cut lengths include both chart margins.
All checks hold before the fresh grid is consulted.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 850000
open scoped Classical
namespace KiwiLean.R412.Routing.Scheme.Catalogue
open Adaptive Bump Perturbation Perturbation.Exact PrivateGrid

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
    [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
    [DecidableEq B] [DecidableEq E] [Fintype B] {T : R.Trial} (H : R.LocalTests)
    {s : R.Output} (hs : T.Explains s)
    (C : R.Catalogue) {raw : E → X → ℚ} {u : X → Bool}

include H hs in
theorem permit : ((C.menu raw u).bins R.tables R.auxiliary s (levels (Fintype.card X))).permit
    (levels (Fintype.card X)) R.M (gridSize (Fintype.card X)) = true := by
  let Z := (C.menu raw u).bins R.tables R.auxiliary s (levels (Fintype.card X))
  have hz : (Z.B:ℝ) = R.densityFactor*R.budget := by
    change ((Perturbation.Exact.density R.M R.N (Fintype.card E) R.b R.Δ *
      (R.budget:ℚ):ℚ):ℝ) = _
    rw [Rat.cast_mul,density_eq,Rat.cast_natCast]
  have hb : 0 < (Z.B:ℝ) := by
    rw [hz,← T.cost_eq H,← T.budget_eq]
    exact mul_pos ((T.profileChart H).density_pos T.O.input) T.O.input.hk
  have hc : 1 ≤ (Z.C:ℝ) := (separationFactor_one T.O.one
    (zero_le_one.trans H.T_large.1)).trans_eq (barrier_eq R).symm
  have hd (x y : X) := (T.distance H x y).1.trans (T.distance H x y).2
  have hd' (x y : X) : (Z.d x y:ℝ) = pdist T.D x y := hs.metric x y
  have hw (i : C.Test) (x : X) :
      (Z.w i x:ℝ) = observed R.sheet.labels labelVertex T.D (C.radius i) x := by
    rw [← C.width_eq (raw := raw) (u := u) i]
    exact weight_eq R.labels_eq hs.metric labelVertex _ _
  have hr (i : C.Test) : 1 ≤ (Z.width i:ℝ) :=
    (C.radius_one i).trans_eq (C.width_eq (raw := raw) (u := u) i).symm
  change Z.permit _ _ _ = _
  rw [Bins.permit,decide_eq_true_iff]
  refine ⟨by exact_mod_cast hc,by exact_mod_cast hb,?_,?_⟩
  · intro x y
    have hh := (hd' x y).trans_le ((hd x y).trans
      (show (Fintype.card X:ℝ) ≤ 2^levels (Fintype.card X) by exact_mod_cast levels_bound _))
    exact_mod_cast hh
  intro i
  have hh := T.ball_bound H (C.radius_one i)
  refine ⟨by exact_mod_cast hr i,?_,?_,?_,?_⟩
  · intro f
    have he := (hs.reads.cuts (C.panel i.1.1) i.1.2 H).cost f
    exact Rat.cast_nonneg.mp ((((C.panel i.1.1).tree T H).nn f).trans_eq he.symm)
  · intro x
    have h₀ : 0 ≤ (Z.w i x:ℝ) := (observed_nn _ _ _ _ x).trans_eq (hw i x).symm
    have h₁ : (Z.w i x:ℝ) ≤ Z.B := by
      rw [hw,hz]
      exact Charts.observed_le (C.radius_one i) hh x
    exact ⟨Rat.cast_nonneg.mp h₀,Rat.cast_le.mp h₁⟩
  · intro x y
    let m := gridSize (Fintype.card X)
    have hM : 1 ≤ (R.M:ℝ) := by
      obtain ⟨W⟩ := T.partitions H
      exact_mod_cast W.pos
    have hu : (Fintype.card X:ℝ) ≤ m := by exact_mod_cast grid_bound _
    have h₁ : 1 ≤ 24*((R.M:ℝ)*Z.C) := by linarith [one_le_mul_of_one_le_of_one_le hM hc]
    have h₂ : (0:ℝ) ≤ m := by positivity
    have hh' := (hd' x y).trans_le ((hd x y).trans (hu.trans ((le_mul_of_one_le_left h₂ h₁).trans
      (le_mul_of_one_le_right (mul_nonneg (by linarith) h₂) (hr i)))))
    exact_mod_cast hh'
  apply (verifyBalls_iff hd' (hw i) (pdist_zero T.D)
    (Rat.cast_nonneg.mp (zero_le_one.trans (hr i))) (Rat.cast_nonneg.mp hb.le)).mpr
  rw [hz,show (Z.width i:ℝ) = C.radius i from C.width_eq (raw := raw) (u := u) i]
  exact hh

#print axioms permit
end KiwiLean.R412.Routing.Scheme.Catalogue
