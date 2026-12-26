import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Two calculus facts for radial potentials. The transverse
curvature is f'(r)/r. Nonpositive radial Laplacian forces f to
decrease on the positive half-line. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Newton

variable {f g h : ℝ → ℝ}
    (F : ∀ r, HasDerivAt f (g r) r)
    (G : ∀ r, HasDerivAt g (h r) r)
include F G

lemma transverse {r : ℝ} (rp : 0 < r)
    {u v : ℝ → ℝ} {w : ℝ} (E : ∀ t, u t = f (√(r^2+t^2)))
    (U : ∀ t, HasDerivAt u (v t) t)
    (V : HasDerivAt v w 0) : w = g r / r := by
  let z (t : ℝ) := √(r^2+t^2)
  have Z (t : ℝ) : HasDerivAt z (t/z t) t := by
    have H := (((hasDerivAt_id' t).pow 2).const_add (r^2)).sqrt (by simp only [Pi.pow_apply]; positivity)
    exact H.congr_deriv (by unfold z; simp only [Pi.pow_apply]; push_cast; ring)
  have D (t : ℝ) : v t = g (z t) * (t/z t) := by
    have A := (F (z t)).comp t (Z t)
    rw [show f ∘ z = u from (funext E).symm] at A
    exact (U t).unique A
  have P : z 0 = r := by simp [z,sqrt_sq rp.le]
  have B := ((G _).comp 0 (Z 0)).mul
    ((hasDerivAt_id' (0:ℝ)).div (Z 0) (by rw [P];exact rp.ne'))
  rw [funext D] at V
  exact (V.unique B).trans (by simp only [Function.comp_apply,P]; field_simp; ring)

lemma radial_decreasing (d : ℕ) (dp : 0 < d)
    (D : ∀ r : ℝ, 0 < r → h r + d * (g r / r) ≤ 0) :
    AntitoneOn f (Ici 0) := by
  let W (r : ℝ) := r^d * g r
  let W' (r : ℝ) := d * r^(d-1) * g r + r^d * h r
  have B (r : ℝ) : HasDerivAt W (W' r) r := by
    simpa [W,W',Pi.mul_def,Pi.pow_def] using ((hasDerivAt_id' r).pow d).mul (G r)
  have A : AntitoneOn W (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := W') (convex_Ici _)
    · exact fun r _ => (B r).continuousAt.continuousWithinAt
    · exact fun r _ => (B r).hasDerivWithinAt
    intro r hr
    rw [interior_Ici] at hr
    have rp : 0 < r := hr
    have L := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg rp.le d) (D r rp)
    have J : r^d = r^(d-1)*r := by rw [← pow_succ,Nat.sub_add_cancel dp]
    refine le_trans (le_of_eq ?_) L
    unfold W'
    rw [J]
    field_simp
    ring
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Ici _)
  · exact fun r _ => (F r).continuousAt.continuousWithinAt
  · exact fun r _ => (F r).hasDerivWithinAt
  intro r hr
  rw [interior_Ici] at hr
  have rp : 0 < r := hr
  have L := A (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) rp.le rp.le
  rw [show W 0 = 0 by simp [W,dp.ne']] at L
  exact nonpos_of_mul_nonpos_right L (pow_pos rp d)

end Newton
end KiwiLean.S0003
