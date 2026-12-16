import KiwiLean.R400.FixedActiveSeparation
import KiwiLean.R400.FixedThreeMarkSupport
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Actual disk recentering gives the active alternative

For the locally univalent branch, the active geometry does not need
singular Schiffer deformations. Use the ordinary explicit disk
automorphisms, whose exact infinitesimal displacement is minus the
regular field in §2. A center that cannot be improved by recentering
therefore has the genuine antipodal-or-three-positive alternative.
-/

namespace KiwiLean.R400.FixedDiskRecentering

open Set Metric Filter Complex
open scoped Topology ComplexConjugate BigOperators
open FixedActiveSeparation FixedStationarityFields FixedThreeMarkSupport FixedUnivalentMarkTrigger
noncomputable section

def diskMove (R : ℝ) (d z : ℂ) : ℂ :=
  (z-d)/(1-conj d*z/(R:ℂ)^2)

private def unitMove (d z : ℂ) : ℂ := (z-d)/(1-conj d*z)

private theorem unit_gap (d z : ℂ) :
    ‖1-conj d*z‖^2-‖z-d‖^2=(1-‖d‖^2)*(1-‖z‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im,Complex.conj_re,Complex.conj_im]
  ring

private theorem unit_den_nonzero {d z : ℂ} (smallD : ‖d‖<1) (smallZ : ‖z‖<1) :
    1-conj d*z ≠ 0 := by
  have small : ‖conj d*z‖<1 := by
    rw [norm_mul, Complex.norm_conj]
    calc
      _ ≤ 1*‖z‖ := mul_le_mul_of_nonneg_right smallD.le (norm_nonneg _)
      _ < 1 := by simpa only [one_mul] using smallZ
  intro h
  have e : conj d*z=1 := (sub_eq_zero.mp h).symm
  rw [e,norm_one] at small
  exact (lt_irrefl _) small

private theorem unitMove_norm {d z : ℂ} (smallD : ‖d‖<1) (smallZ : ‖z‖<1) :
    ‖unitMove d z‖<1 := by
  have dn := unit_den_nonzero smallD smallZ
  have pos := norm_pos_iff.mpr dn
  unfold unitMove
  rw [norm_div]
  apply (div_lt_one pos).2
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  have gap := unit_gap d z
  have d2 := (pow_lt_one_iff_of_nonneg (norm_nonneg d) (by decide : (2:ℕ) ≠ 0)).2 smallD
  have z2 := (pow_lt_one_iff_of_nonneg (norm_nonneg z) (by decide : (2:ℕ) ≠ 0)).2 smallZ
  linarith [mul_pos (sub_pos.mpr d2) (sub_pos.mpr z2)]

private theorem scaled_norm_lt {R : ℝ} {z : ℂ} (positive : 0<R) (inside : ‖z‖<R) :
    ‖z/(R:ℂ)‖<1 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos positive]
  exact (div_lt_one positive).2 inside

private theorem normalized_den (d z : ℂ) {R : ℝ} (rn : (R:ℂ) ≠ 0) :
    conj (d/(R:ℂ))*(z/(R:ℂ)) = conj d*z/(R:ℂ)^2 := by
  rw [map_div₀,Complex.conj_ofReal]
  field_simp [rn]

theorem diskMove_den_nonzero {R : ℝ} {d z : ℂ}
    (positive : 0<R) (dIn : ‖d‖<R) (zIn : ‖z‖<R) :
    1-conj d*z/(R:ℂ)^2 ≠ 0 := by
  rw [← normalized_den d z (Complex.ofReal_ne_zero.2 positive.ne')]
  exact unit_den_nonzero (scaled_norm_lt positive dIn) (scaled_norm_lt positive zIn)

theorem diskMove_norm_lt {R : ℝ} {d z : ℂ}
    (positive : 0<R) (dIn : ‖d‖<R) (zIn : ‖z‖<R) :
    ‖diskMove R d z‖<R := by
  have rn := Complex.ofReal_ne_zero.2 positive.ne'
  have scale : diskMove R d z = (R:ℂ)*unitMove (d/(R:ℂ)) (z/(R:ℂ)) := by
    unfold diskMove unitMove
    rw [normalized_den d z rn]
    field_simp [rn,diskMove_den_nonzero positive dIn zIn]
  rw [scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos positive]
  exact mul_lt_of_lt_one_right positive (unitMove_norm (scaled_norm_lt positive dIn)
    (scaled_norm_lt positive zIn))

theorem diskMove_analytic_at {R : ℝ} {d z : ℂ}
    (positive : 0<R) (dIn : ‖d‖<R) (zIn : ‖z‖<R) :
    AnalyticAt ℂ (diskMove R d) z := by
  have num : AnalyticAt ℂ (fun w : ℂ => w-d) z := analyticAt_id.sub analyticAt_const
  have den : AnalyticAt ℂ (fun w : ℂ => 1-conj d*w/(R:ℂ)^2) z :=
    analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).div_const)
  exact num.div den (diskMove_den_nonzero positive dIn zIn)

theorem diskMove_left_inverse {R : ℝ} {d z : ℂ}
    (positive : 0<R) (dIn : ‖d‖<R) (zIn : ‖z‖<R) :
    diskMove R (-d) (diskMove R d z)=z := by
  let k : ℂ := conj d/(R:ℂ)^2
  have norm (w : ℂ) : conj d*w/(R:ℂ)^2=k*w := by dsimp only [k]; ring
  have aSafe : 1-k*z≠0 := by
    rw [← norm]
    exact diskMove_den_nonzero positive dIn zIn
  have kSafe : 1-k*d≠0 := by
    rw [← norm]
    exact diskMove_den_nonzero positive dIn dIn
  simp only [diskMove,map_neg,neg_mul,neg_div,sub_neg_eq_add,norm]
  have numerator : (z-d)/(1-k*z)+d=z*(1-k*d)/(1-k*z) := by
    apply (eq_div_iff aSafe).2
    rw [add_mul, div_mul_cancel₀ _ aSafe]
    ring
  have denominator : 1+k*((z-d)/(1-k*z))=(1-k*d)/(1-k*z) := by
    apply (eq_div_iff aSafe).2
    rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ aSafe]
    ring
  rw [numerator,denominator,mul_div_assoc,mul_div_cancel_right₀ _ (div_ne_zero kSafe aSafe)]

private theorem diskMove_0 (R : ℝ) (z : ℂ) : diskMove R 0 z=z := by simp [diskMove]

def movingMark (R : ℝ) (coeff z : ℂ) (t : ℝ) : ℂ :=
  diskMove R ((t:ℂ)*coeff) z

theorem movingMark_deriv (R : ℝ) (coeff z : ℂ) :
    HasDerivAt (movingMark R coeff z) (-diskField R coeff z) 0 := by
  let G : ℂ → ℂ := fun t => (z-t*coeff)/(1-(t*conj coeff)*z/(R:ℂ)^2)
  have num := ((hasDerivAt_id (0:ℂ)).mul_const coeff).const_sub z
  have den := ((((hasDerivAt_id (0:ℂ)).mul_const (conj coeff)).mul_const z).div_const
    ((R:ℂ)^2)).const_sub (1:ℂ)
  have d : HasDerivAt G _ 0 := num.div den (by simp)
  have e : movingMark R coeff z = fun t : ℝ => G (t:ℂ) := by
    funext t
    simp only [movingMark,diskMove,G,map_mul,Complex.conj_ofReal]
  rw [e]
  apply (d.comp_ofReal : HasDerivAt (fun t : ℝ => G (t:ℂ)) _ 0).congr_deriv
  simp [diskField]
  ring

def radialOfDisk {ι : Type*} (R : ℝ) (z : ι → ℂ) :
    ℂ →ₗ[ℝ] ({i : ι // ‖z i‖=1} → ℝ) where
  toFun coeff i := (diskField R coeff (z i.1)/z i.1).re
  map_add' coeff another := by
    ext i
    change (diskField R (coeff+another) (z i.1)/z i.1).re =
      (diskField R coeff (z i.1)/z i.1).re+(diskField R another (z i.1)/z i.1).re
    have linear : diskField R (coeff+another) (z i.1)/z i.1 =
        diskField R coeff (z i.1)/z i.1+diskField R another (z i.1)/z i.1 := by
      simp only [diskField,map_add]
      ring
    rw [linear,Complex.add_re]
  map_smul' r coeff := by
    ext i
    change (diskField R (r • coeff) (z i.1)/z i.1).re =
      r*(diskField R coeff (z i.1)/z i.1).re
    have linear : diskField R (r • coeff) (z i.1)/z i.1 =
        (r:ℂ)*(diskField R coeff (z i.1)/z i.1) := by
      simp only [diskField,Complex.real_smul,map_mul,Complex.conj_ofReal]
      ring
    rw [linear,Complex.re_ofReal_mul]

/-- No feasible or stationary Schiffer directions are inputs. This
uses only genuine recentering at a normalized minimum for its marks. -/
theorem activeGeometry_of_minimum_center (z : Fin 3 → ℂ) (inside : ∀ i, ‖z i‖≤1)
    {R : ℝ} (large : 1<R)
    (minimal : ∀ d : ℂ, ‖d‖<R → ∃ i, 1≤‖diskMove R d (z i)‖) :
    ActiveGeometry (z 0) (z 1) (z 2) := by
  let S := (radialOfDisk R z).range
  let allowed : (ℝ → Fin 3 → ℂ) → Prop := fun p =>
    ∃ coeff : ℂ, p = fun t i => movingMark R coeff (z i) t
  have noImprove (p : ℝ→Fin 3→ℂ) (hp : allowed p) :
      ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), ∃ i, 1≤‖p t i‖ := by
    obtain ⟨coeff,rfl⟩ := hp
    have cont : Continuous (fun t : ℝ => ‖(t:ℂ)*coeff‖) := by fun_prop
    have pos : 0<R := zero_lt_one.trans large
    have near : ∀ᶠ t : ℝ in nhds (0:ℝ), ‖(t:ℂ)*coeff‖<R := by
      have z0 : ‖((0:ℝ):ℂ)*coeff‖<R := by simpa using pos
      exact cont.continuousAt (isOpen_Iio.mem_nhds z0)
    filter_upwards [near.filter_mono nhdsWithin_le_nhds] with t ht
    exact minimal _ ht
  have feasible (v : {i : Fin 3 // ‖z i‖=1} → ℝ) (hv : v ∈ S) :
      ∃ p, allowed p ∧ (∀ i, p 0 i=z i) ∧
        (∀ i, ContinuousAt (fun t => p t i) 0) ∧
        ∀ i : {i : Fin 3 // ‖z i‖=1}, HasDerivAt (fun t => ‖p t i.1‖^2) (-2*v i) 0 := by
    obtain ⟨coeff,he⟩ := hv
    let p : ℝ→Fin 3→ℂ := fun t i => movingMark R coeff (z i) t
    have start (i : Fin 3) : p 0 i=z i := by simp [p,movingMark,diskMove_0]
    refine ⟨p, ⟨coeff,rfl⟩, start, (fun i => (movingMark_deriv R coeff (z i)).continuousAt), ?_⟩
    intro i
    rw [← he]
    exact radial_square_deriv (start i.1) i.property (movingMark_deriv R coeff (z i.1))
  obtain ⟨w, hn, mass, eq⟩ := stationary_active_weights z inside S allowed noImprove feasible
  apply activeGeometry_of_disk_field_stationarity z w hn mass large
  intro coeff
  exact eq (radialOfDisk R z coeff) (LinearMap.mem_range_self _ coeff)

end
end KiwiLean.R400.FixedDiskRecentering
