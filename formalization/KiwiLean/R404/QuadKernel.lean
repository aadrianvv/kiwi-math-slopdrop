import KiwiLean.R404.QuadRegular

/-! Physical scaling gives convergence of projected marks.
The common width sequence sets the scale of the domains. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

variable {V : ℕ → Set Site} {z : ℕ → ℂ} {L : ℕ → ℝ} {a : ℂ} {B : ℝ}

theorem Nested.stable (h : Nested V L) (D : ∀ n, DiskMap (V n))
    (bp : 0 < B) (cones : ∀ᶠ n in atTop, Cone (V n) 0 (z n) (L n) B)
    (lim : Tendsto (fun n => z n / (L n:ℂ)) atTop (𝓝 a)) : Stable V z := by
  refine ⟨2*B+1,by positivity,?_⟩
  intro m mp
  let t := 1/(m+1)
  have tp : 0 < t := by unfold t;positivity
  have ts : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have tiny : m*t ≤ 1 := by
    rw [show t = 1/(m+1) from rfl,← mul_div_assoc,mul_one,div_le_one (by positivity)]
    linarith
  obtain ⟨k,large⟩ := exists_nat_gt (30*B/t)
  have kp : 0 < k := by exact_mod_cast ((by positivity : 0 < 30*B/t).trans large)
  have fine := ((div_lt_iff₀ tp).mp large).le
  refine ⟨k,?_⟩
  intro δ dp
  obtain ⟨c,cp,cs,small,near⟩ := normal_close lim (show 0 < t/4 by positivity) dp
  obtain ⟨N,go⟩ := eventually_atTop.mp cones
  filter_upwards [near,h c cp cs,eventually_ge_atTop N] with n close incl high j hj
  obtain ⟨sub,rev⟩ := incl j hj
  have left := go _ high
  have right := go _ (high.trans hj)
  have ln := left.width
  have lj := right.width
  refine left.matched right (D n) (D j) tp ts tiny kp fine (by positivity) (by positivity)
    ?_ sub rev ?_
  · rwa [show c*L j/L n*(c*L n/L j) = c*c by field_simp]
  have low := close j hj
  have eq : ((c*L j/L n:ℝ):ℂ)*z n - z j =
      (L j:ℂ)*((c:ℂ)*(z n/(L n:ℂ))-z j/(L j:ℂ)) := by
    push_cast
    have nl : (L n:ℂ) ≠ 0 := by exact_mod_cast ln.ne'
    have jl : (L j:ℂ) ≠ 0 := by exact_mod_cast lj.ne'
    field_simp
  rw [dist_eq_norm,eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos lj,← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left low.le lj.le).trans_eq (by ring)

#print axioms Nested.stable

end
end KiwiLean.R404.Triangular.QuadLimit
