import KiwiLean.R404.DriveBarrier

/-! A maximal inequality for the original lattice tip, valid before
completion and independent of the number of steps in the interval. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical
variable {U : Set Site} {ε K A M b a v : ℝ} (P : Plan U ε K A M b) (s t : ℝ)

theorem maximal (fine : Fine A a ε) (vp : |v| ≤ 1) (k : ℕ) (y : P.pos) (h : ℝ) :
    (∫ ω, hit P s t v k y h ω ∂crit) ≤
      barrier a s t (mesh ε) (P.view y).state.clock h := by
  induction k generalizing y h with
  | zero =>
    by_cases hp : h ≤ 0
    · simpa [hit,peak,hp] using barrier_trivial s t fine.large hp (mesh ε) (P.view y).state.clock
    simp [hit,peak,hp,barrier,(Real.exp_pos _).le]
  | succ k ih =>
    by_cases hp : h ≤ 0
    · have b : ∀ ω, ‖hit P s t v (k+1) y h ω‖ ≤ 1 := by
        intro ω
        unfold hit
        split <;> simp
      have l := norm_integral_le_of_norm_le_const (μ:=crit) (Eventually.of_forall b)
      rw [probReal_univ,mul_one,Real.norm_eq_abs] at l
      exact (le_abs_self _).trans (l.trans (barrier_trivial s t fine.large hp _ _))
    cases active : P.rule y with
    | halt => simp [hit,peak,active,hp,barrier,(Real.exp_pos _).le]
    | go _ r =>
      rw [hit_go P s t v r active (lt_of_not_ge hp)]
      let f := fun ω => ∫ ν, hit P s t v k (r.dest ω)
        (h-v*window P s t k y*r.tip ω) ν ∂crit
      let B := barrier a s t (mesh ε) (P.view y).state.clock h
      have fi : Integrable f crit := by
        apply Reads.integrable _ (fe r)
        intro ω ν he
        simp only [f,Round.dest,Round.tip,read_round r ω ν he]
      have ci : Integrable (coupon P s t r a v k) crit :=
        (read_step r (fun x z => Real.exp
          (a*v*window P s t k y*x - 32*a^2*window P s t k y*z))).integrable (fe r)
      have e := integral_mono fi (ci.mul_const B) (fun ω =>
        (ih (r.dest ω) _).trans (coupon_step P s t r a v h k ω))
      rw [integral_mul_const] at e
      exact e.trans (mul_le_of_le_one_left (Real.exp_pos _).le (coupon_mean P s t r fine vp k))


theorem excursion_bound (fin : U.Finite) (fine : Fine A a ε) (vp : |v| ≤ 1)
    (order : s ≤ t) (h : ℝ) :
    (crit).real (excursion P s t v h) ≤
      Real.exp (-a*h+32*a^2*(t-s+2*mesh ε^2)) := by
  have m := finite_local_measurable (show (P.view P.first).sites.Finite by rwa [P.sites])
    (read_peak P s t v U.ncard P.first)
  have me : MeasurableSet (excursion P s t v h) := measurableSet_le measurable_const m
  rw [← integral_indicator_one me]
  refine (maximal P s t fine vp U.ncard P.first h).trans ?_
  apply Real.exp_le_exp.mpr
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine max_le (by linarith [sq_nonneg (mesh ε)]) ?_
  linarith [le_max_right (P.view P.first).state.clock s]

#print axioms excursion_bound

end
end KiwiLean.R404.Triangular.Drive
