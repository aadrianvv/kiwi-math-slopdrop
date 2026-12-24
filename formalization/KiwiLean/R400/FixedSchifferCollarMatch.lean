import KiwiLean.R400.FixedSchifferExterior
import KiwiLean.R400.FixedSchifferTimeTaylor
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual Schiffer exterior and inner formulas agree to quadratic order in C¹

Complexify the time of the damped exterior map. The two functions on
the matching collar are f(Φ_t(z)) and f(z)+t f'(z)v(z). Their values
and their spatial derivatives have the same time-zero values and
first time derivatives. Apply the compact time estimate to the two
actual joint-analytic formulas, keeping the original f-domain.
-/

namespace KiwiLean.R400.FixedSchifferCollarMatch

open Complex Set Metric Filter
open scoped Topology
open FixedSchifferExterior FixedSchifferTimeTaylor
noncomputable section

def complexMotion (C : ℝ) (v : ℂ→ℂ) (p : ℂ × ℂ) : ℂ :=
  (p.2+p.1*v p.2)/(1+(C:ℂ)*p.1^2)

def complexSpeed (C : ℝ) (v : ℂ→ℂ) (p : ℂ × ℂ) : ℂ :=
  (1+p.1*deriv v p.2)/(1+(C:ℂ)*p.1^2)

def outerFamily (C : ℝ) (f v : ℂ→ℂ) (p : ℂ × ℂ) : ℂ :=
  f (complexMotion C v p)

def outerSpatialFamily (C : ℝ) (f v : ℂ→ℂ) (p : ℂ × ℂ) : ℂ :=
  deriv f (complexMotion C v p)*complexSpeed C v p

def innerFamily (f v : ℂ→ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  f z + (t:ℂ)*(deriv f z*v z)

private theorem complexMotion_real (C : ℝ) (v : ℂ→ℂ) (t : ℝ) (z : ℂ) :
    complexMotion C v ((t:ℂ),z) = adjustedMotion C v t z := by
  simp only [complexMotion,adjustedMotion,ofReal_add,ofReal_one,ofReal_mul,ofReal_pow]

private theorem motion_zero (C : ℝ) (v : ℂ→ℂ) (z : ℂ) :
    complexMotion C v (0,z)=z := by simp [complexMotion]

private theorem speed_zero (C : ℝ) (v : ℂ→ℂ) (z : ℂ) :
    complexSpeed C v (0,z)=1 := by simp [complexSpeed]

private theorem affineDamped_analytic (C : ℝ) {g : ℂ→ℂ} {z : ℂ}
    (ag : AnalyticAt ℂ g z) (A : ℂ→ℂ) (aA : AnalyticAt ℂ A z) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => (A p.2+p.1*g p.2)/(1+(C:ℂ)*p.1^2)) (0,z) := by
  let u := ContinuousLinearMap.fst ℂ ℂ ℂ
  let w := ContinuousLinearMap.snd ℂ ℂ ℂ
  have fst : AnalyticAt ℂ Prod.fst ((0:ℂ),z) := u.analyticAt _
  have snd : AnalyticAt ℂ Prod.snd ((0:ℂ),z) := w.analyticAt _
  have den : AnalyticAt ℂ (fun p : ℂ × ℂ => 1+(C:ℂ)*p.1^2) (0,z) :=
    analyticAt_const.add (analyticAt_const.mul (fst.pow 2))
  exact ((aA.comp snd).add (fst.mul (ag.comp snd))).div den (by simp)

private theorem outer_analytic (C : ℝ) {f v : ℂ→ℂ} {z : ℂ}
    (af : AnalyticAt ℂ f z) (av : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (outerFamily C f v) (0,z) := by
  have fz : AnalyticAt ℂ f (complexMotion C v (0,z)) := by rwa [motion_zero]
  have aMotion : AnalyticAt ℂ (complexMotion C v) (0,z) :=
    affineDamped_analytic C av id analyticAt_id
  exact fz.comp aMotion

private theorem outerSpatial_analytic (C : ℝ) {f v : ℂ→ℂ} {z : ℂ}
    (af : AnalyticAt ℂ f z) (av : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (outerSpatialFamily C f v) (0,z) := by
  have fz : AnalyticAt ℂ (deriv f) (complexMotion C v (0,z)) := by
    rw [motion_zero]
    exact af.deriv
  have aMotion : AnalyticAt ℂ (complexMotion C v) (0,z) :=
    affineDamped_analytic C av id analyticAt_id
  have aSpeed : AnalyticAt ℂ (complexSpeed C v) (0,z) :=
    affineDamped_analytic C av.deriv (fun _ : ℂ => 1) analyticAt_const
  exact (fz.comp aMotion).mul aSpeed

private theorem affineDamped_deriv (C : ℝ) (A B : ℂ) :
    HasDerivAt (fun t : ℂ => (A+t*B)/(1+(C:ℂ)*t^2)) B 0 := by
  have num := ((hasDerivAt_id (0:ℂ)).mul_const B).const_add A
  have den : HasDerivAt (fun t : ℂ => 1+(C:ℂ)*t^2) 0 0 := by
    simpa using (((hasDerivAt_pow 2 (0:ℂ)).const_mul (C:ℂ))).const_add 1
  have h := num.div den (by norm_num)
  change HasDerivAt (fun t : ℂ => (A+t*B)/(1+(C:ℂ)*t^2)) _ 0 at h
  simpa using h

private theorem outer_time_zero (C : ℝ) {f v : ℂ→ℂ} {z : ℂ}
    (af : AnalyticAt ℂ f z) (av : AnalyticAt ℂ v z) :
    timePartial (outerFamily C f v) (0,z)=deriv f z*v z := by
  have move : HasDerivAt (fun t : ℂ => complexMotion C v (t,z)) (v z) 0 :=
    affineDamped_deriv C z (v z)
  have fd : HasDerivAt f (deriv f z) (complexMotion C v (0,z)) := by
    rw [motion_zero]
    exact af.differentiableAt.hasDerivAt
  have D : HasDerivAt (fun t : ℂ => outerFamily C f v (t,z)) (deriv f z*v z) 0 :=
    fd.comp 0 move
  exact (complex_slice_deriv (outer_analytic C af av)).deriv.symm.trans D.deriv

private theorem spatial_time_zero (C : ℝ) {f v : ℂ→ℂ} {z : ℂ}
    (af : AnalyticAt ℂ f z) (av : AnalyticAt ℂ v z) :
    timePartial (outerSpatialFamily C f v) (0,z) =
      deriv (deriv f) z*v z+deriv f z*deriv v z := by
  have move : HasDerivAt (fun t : ℂ => complexMotion C v (t,z)) (v z) 0 :=
    affineDamped_deriv C z (v z)
  have speed : HasDerivAt (fun t : ℂ => complexSpeed C v (t,z)) (deriv v z) 0 :=
    affineDamped_deriv C 1 (deriv v z)
  have fd : HasDerivAt (deriv f) (deriv (deriv f) z) (complexMotion C v (0,z)) := by
    rw [motion_zero]
    exact af.deriv.differentiableAt.hasDerivAt
  have dd := fd.comp 0 move
  change HasDerivAt (fun t : ℂ => deriv f (complexMotion C v (t,z))) _ 0 at dd
  have mult := dd.mul speed
  change HasDerivAt (fun t : ℂ => outerSpatialFamily C f v (t,z)) _ 0 at mult
  have D : HasDerivAt (fun t : ℂ => outerSpatialFamily C f v (t,z))
      (deriv (deriv f) z*v z+deriv f z*deriv v z) 0 := by
    simpa only [speed_zero,motion_zero,mul_one] using mult
  exact (complex_slice_deriv (outerSpatial_analytic C af av)).deriv.symm.trans D.deriv

private theorem spatial_eq_deriv {C t : ℝ} {f v : ℂ→ℂ} {z : ℂ}
    (av : AnalyticAt ℂ v z) (af : AnalyticAt ℂ f (adjustedMotion C v t z)) :
    deriv (fun u => f (adjustedMotion C v t u)) z=outerSpatialFamily C f v ((t:ℂ),z) := by
  have move : HasDerivAt (adjustedMotion C v t)
      ((1+(t:ℂ)*deriv v z)/((1+C*t^2:ℝ):ℂ)) z :=
    ((hasDerivAt_id z).add (av.differentiableAt.hasDerivAt.const_mul (t:ℂ))).div_const _
  have D := (af.differentiableAt.hasDerivAt.comp z move).deriv
  change deriv (fun u => f (adjustedMotion C v t u)) z = _ at D
  simpa only [outerSpatialFamily,complexMotion_real,complexSpeed,ofReal_add,ofReal_one,
    ofReal_mul,ofReal_pow] using D

private theorem innerSpatial {f v : ℂ→ℂ} {z : ℂ}
    (af : AnalyticAt ℂ f z) (av : AnalyticAt ℂ v z) (t : ℝ) :
    deriv (innerFamily f v t) z = deriv f z +
      (t:ℂ)*(deriv (deriv f) z*v z+deriv f z*deriv v z) := by
  exact (af.differentiableAt.hasDerivAt.add
    ((af.deriv.differentiableAt.hasDerivAt.mul av.differentiableAt.hasDerivAt).const_mul (t:ℂ))).deriv

/-- Actual quadratic C¹ matching on a real-time compact collar. The only domain
condition for nonzero time is legitimate evaluation inside f's analytic region. -/
theorem actual_quadratic_collar_matching {f v : ℂ→ℂ} {K : Set ℂ} {C ε : ℝ}
    (compact : IsCompact K) (af : AnalyticOnNhd ℂ f K) (av : AnalyticOnNhd ℂ v K)
    (ep : 0<ε) (legal : ∀ t : ℝ, |t|≤ε → ∀ z∈K, AnalyticAt ℂ f (adjustedMotion C v t z)) :
    ∃ δ D : ℝ, 0<δ ∧ 0≤D ∧ ∀ t : ℝ, |t|≤δ → ∀ z∈K,
      ‖f (adjustedMotion C v t z)-innerFamily f v t z‖ ≤ D*t^2 ∧
      ‖deriv (fun u => f (adjustedMotion C v t u)) z-deriv (innerFamily f v t) z‖ ≤ D*t^2 := by
  obtain ⟨d₀,B₀,d₀p,B₀p,rem₀⟩ := uniform_quadratic_time_remainder compact
    (fun z hz => outer_analytic C (af z hz) (av z hz))
  obtain ⟨d₁,B₁,d₁p,B₁p,rem₁⟩ := uniform_quadratic_time_remainder compact
    (fun z hz => outerSpatial_analytic C (af z hz) (av z hz))
  let δ := min ε (min d₀ d₁)
  let D := max B₀ B₁
  refine ⟨δ,D,lt_min ep (lt_min d₀p d₁p),B₀p.trans (le_max_left _ _),?_⟩
  intro t ht z hz
  have t₀ := ht.trans ((min_le_right ε (min d₀ d₁)).trans (min_le_left _ _))
  have t₁ := ht.trans ((min_le_right ε (min d₀ d₁)).trans (min_le_right _ _))
  have val := rem₀ t t₀ z hz
  have der := rem₁ t t₁ z hz
  have valForm :
      outerFamily C f v ((t:ℂ),z)-outerFamily C f v (0,z)-
        (t:ℂ)*timePartial (outerFamily C f v) (0,z) =
      f (adjustedMotion C v t z)-innerFamily f v t z := by
    rw [outer_time_zero C (af z hz) (av z hz)]
    simp only [outerFamily,complexMotion_real,motion_zero,innerFamily]
    ring
  have derForm :
      outerSpatialFamily C f v ((t:ℂ),z)-outerSpatialFamily C f v (0,z)-
        (t:ℂ)*timePartial (outerSpatialFamily C f v) (0,z) =
      deriv (fun u => f (adjustedMotion C v t u)) z-deriv (innerFamily f v t) z := by
    rw [spatial_time_zero C (af z hz) (av z hz),
      spatial_eq_deriv (av z hz) (legal t (ht.trans (min_le_left _ _)) z hz),
      innerSpatial (af z hz) (av z hz)]
    simp only [outerSpatialFamily,motion_zero,speed_zero,mul_one]
    ring
  rw [valForm] at val
  rw [derForm] at der
  exact ⟨val.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg t)),
    der.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg t))⟩

/-- The actual outer-domain estimate provides legal evaluation automatically
on every compact collar contained in the common domain. -/
theorem exists_actual_matched_collar {R r : ℝ} {x : ℂ} {f v : ℂ→ℂ} {K : Set ℂ}
    (rp : 0<R) (rpos : 0<r) (gap : ‖x‖+r<R)
    (av : AnalyticOnNhd ℂ v (closedExterior R r x))
    (tangent : ∀ z : ℂ, ‖z‖=R → (v z/z).re=0)
    (af : AnalyticOnNhd ℂ f (ball (0:ℂ) R))
    (compact : IsCompact K) (inExterior : K ⊆ exterior R r x) :
    ∃ C δ D : ℝ, 0<C ∧ 0<δ ∧ 0≤D ∧ ∀ t : ℝ, |t|≤δ →
      MapsTo (adjustedMotion C v t) (exterior R r x) (ball (0:ℂ) R) ∧
      ∀ z∈K, ‖f (adjustedMotion C v t z)-innerFamily f v t z‖ ≤ D*t^2 ∧
        ‖deriv (fun u => f (adjustedMotion C v t u)) z-deriv (innerFamily f v t) z‖ ≤ D*t^2 := by
  have inClosed : K ⊆ closedExterior R r x := inExterior.trans
    (inter_subset_inter ball_subset_closedBall (compl_subset_compl.2 ball_subset_closedBall))
  obtain ⟨C,ε,cp,ep,maps⟩ := exists_adjusted_exterior_motion rp rpos gap av tangent
  have dpos : 0<ε/2 := by positivity
  have legal (t : ℝ) (ht : |t|≤ε/2) (z : ℂ) (hz : z∈K) :
      AnalyticAt ℂ f (adjustedMotion C v t z) :=
    af _ (maps t (by linarith) (inExterior hz))
  obtain ⟨d,D,dp,Dp,matching⟩ :=
    actual_quadratic_collar_matching compact (af.mono (inExterior.trans inter_subset_left))
      (av.mono inClosed) dpos legal
  refine ⟨C,min d (ε/2),D,cp,lt_min dp dpos,Dp,?_⟩
  intro t ht
  have safe := ht.trans (min_le_right d (ε/2))
  exact ⟨maps t (by linarith),matching t (ht.trans (min_le_left _ _))⟩

end
end KiwiLean.R400.FixedSchifferCollarMatch
