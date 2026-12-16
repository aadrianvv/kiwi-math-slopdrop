import KiwiLean.R400.FixedSchifferCollarMatch
import KiwiLean.R400.FixedSchifferStraighteningControl
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The actual compact Schiffer collar remains regular and avoids 0 and 1

A compact collar contains neither marked value-points nor critical points.
The first-order inner variation and the verified quadratic mismatch
conditionally glue with any given C¹ cutoff. A single uniform time
interval makes the complex-linear differential bounded away from zero
and keeps both marked values omitted on the collar. Hence its actual
Beltrami quotient is O(t²), with no assumed derivative lower bound.
-/

namespace KiwiLean.R400.FixedSchifferCollarRegularity

open Complex Set Metric Filter
open scoped Topology ContDiff
open FixedSchifferExterior FixedSchifferCollarMatch FixedSchifferStraighteningControl
noncomputable section

private theorem wirtinger_collarBlend {χ outer inner : ℂ→ℂ} {z A B : ℂ}
    {Dc : ℂ→L[ℝ] ℂ} (hχ : HasFDerivAt χ Dc z)
    (ho : HasDerivAt outer A z) (hi : HasDerivAt inner B z) :
    wirtinger (fderiv ℝ (collarBlend χ outer inner) z) =
      B+χ z*(A-B)+wirtinger Dc*(outer z-inner z) := by
  let out := (ContinuousLinearMap.toSpanSingleton ℂ A).restrictScalars ℝ
  let inn := (ContinuousLinearMap.toSpanSingleton ℂ B).restrictScalars ℝ
  have do₁ : HasFDerivAt outer out z := ho.hasFDerivAt.restrictScalars ℝ
  have di₁ : HasFDerivAt inner inn z := hi.hasFDerivAt.restrictScalars ℝ
  have d := di₁.add (hχ.mul (do₁.sub di₁))
  change HasFDerivAt (collarBlend χ outer inner) _ z at d
  rw [d.fderiv]
  have outAt (u : ℂ) : out u=u*A := rfl
  have innAt (u : ℂ) : inn u=u*B := rfl
  simp only [wirtinger,add_apply,sub_apply,smul_apply,outAt,innAt,smul_eq_mul,Pi.sub_apply,one_mul]
  ring_nf
  rw [I_sq]
  ring

private theorem wirtinger_norm_bounds (D : ℂ→L[ℝ] ℂ) :
    ‖wirtinger D‖≤‖D‖ ∧ ‖wirtingerBar D‖≤‖D‖ := by
  have d1 : ‖D 1‖≤‖D‖ := by simpa only [norm_one,mul_one] using D.le_opNorm (1:ℂ)
  have di : ‖D I‖≤‖D‖ := by simpa only [norm_I,mul_one] using D.le_opNorm I
  have di' : ‖I*D I‖≤‖D‖ := by simpa only [norm_mul,norm_I,one_mul] using di
  have two : ‖(2:ℂ)‖=2 := by norm_num
  constructor
  · rw [wirtinger,norm_div,two,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (norm_sub_le _ _).trans (by linarith)
  · rw [wirtingerBar,norm_div,two,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (norm_add_le _ _).trans (by linarith)

private theorem compact_norm_bound {E : Type*} [SeminormedAddCommGroup E] {K : Set ℂ}
    (compact : IsCompact K) {g : ℂ→E} (cg : ContinuousOn g K) :
    ∃ M : ℝ, 0≤M ∧ ∀ z∈K, ‖g z‖≤M := by
  obtain ⟨M,hM⟩ := (compact.image_of_continuousOn cg).isBounded.exists_norm_le
  exact ⟨max M 0,le_max_right _ _,fun z hz => (hM _ ⟨z,hz,rfl⟩).trans (le_max_left _ _)⟩

private theorem compact_norm_gap {K : Set ℂ} (compact : IsCompact K) (nonempty : K.Nonempty)
    {g : ℂ→ℂ} (cg : ContinuousOn g K) (nonzero : ∀ z∈K, g z≠0) :
    ∃ m : ℝ, 0<m ∧ ∀ z∈K, m≤‖g z‖ := by
  obtain ⟨z,hz,hmin⟩ := compact.exists_isMinOn nonempty cg.norm
  exact ⟨‖g z‖,norm_pos_iff.mpr (nonzero z hz),fun u hu => hmin hu⟩

/-- Quantitative regularity of the actual splice on a compact transition collar.
The cutoff is supplied C¹; marks on the outer or inner regions are handled separately. -/
theorem actual_collar_beltrami_and_omission {f v χ : ℂ→ℂ} {K : Set ℂ} {C ε : ℝ}
    (compact : IsCompact K) (nonempty : K.Nonempty)
    (af : AnalyticOnNhd ℂ f K) (av : AnalyticOnNhd ℂ v K) (cutoff : ContDiff ℝ 1 χ)
    (ep : 0<ε) (legal : ∀ t : ℝ, |t|≤ε → ∀ z∈K, AnalyticAt ℂ f (adjustedMotion C v t z))
    (avoids : ∀ z∈K, f z≠0 ∧ f z≠1) (noncritical : ∀ z∈K, deriv f z≠0) :
    ∃ δ m E : ℝ, 0<δ ∧ 0<m ∧ 0≤E ∧ ∀ t : ℝ, |t|≤δ → ∀ z∈K,
      let g := collarBlend χ (fun u => f (adjustedMotion C v t u)) (innerFamily f v t)
      g z≠0 ∧ g z≠1 ∧ m≤‖wirtinger (fderiv ℝ g z)‖ ∧
        ‖wirtingerBar (fderiv ℝ g z)/wirtinger (fderiv ℝ g z)‖≤E*t^2 := by
  obtain ⟨d,D,dp,Dp,matching⟩ := actual_quadratic_collar_matching compact af av ep legal
  obtain ⟨N,Np,χBound⟩ := compact_norm_bound compact cutoff.continuous.continuousOn
  obtain ⟨M,Mp,DχBound⟩ := compact_norm_bound compact
    (cutoff.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨mF,mFp,minF⟩ := compact_norm_gap compact nonempty af.continuousOn (fun z h => (avoids z h).1)
  obtain ⟨mOne,mOnep,minOne⟩ := compact_norm_gap compact nonempty
    (af.continuousOn.sub continuousOn_const) (fun z h => sub_ne_zero.mpr (avoids z h).2)
  obtain ⟨mD,mDp,minD⟩ := compact_norm_gap compact nonempty af.deriv.continuousOn noncritical
  let valueJet : ℂ→ℂ := fun z => deriv f z*v z
  let spatialJet : ℂ→ℂ := fun z => deriv (deriv f) z*v z+deriv f z*deriv v z
  have avalue : AnalyticOnNhd ℂ valueJet K := fun z h => (af z h).deriv.mul (av z h)
  have aspatial : AnalyticOnNhd ℂ spatialJet K := by
    intro z h
    exact (((af z h).deriv.deriv).mul (av z h)).add ((af z h).deriv.mul (av z h).deriv)
  obtain ⟨A,Ap,jetVal⟩ := compact_norm_bound compact avalue.continuousOn
  obtain ⟨B,Bp,jetSp⟩ := compact_norm_bound compact aspatial.continuousOn
  let cap : ℝ→ℝ := fun t => |t| * max A B + ((N+M)*D)*t^2
  let gate : ℝ := min mF (min mOne (mD/2))
  have gatep : 0<gate := lt_min mFp (lt_min mOnep (by linarith))
  have cap0 : cap 0<gate := by simpa [cap] using gatep
  have cCap : ContinuousAt cap 0 := by fun_prop
  obtain ⟨r,rp,rSmall⟩ := Metric.mem_nhds_iff.mp (cCap.eventually (isOpen_Iio.mem_nhds cap0))
  let δ := min (min d ε) (r/2)
  let m := mD/2
  have mp : 0<m := by dsimp [m]; linarith
  refine ⟨δ,m,M*D/m,lt_min (lt_min dp ep) (by positivity),mp,by positivity,?_⟩
  intro t ht z hz
  have tD : |t|≤d := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
  have tE : |t|≤ε := ht.trans ((min_le_left _ _).trans (min_le_right _ _))
  have tr : |t|<r := (ht.trans (min_le_right _ _)).trans_lt (by linarith)
  have capSmall : cap t<gate := rSmall (by simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs] using tr)
  let outer : ℂ→ℂ := fun u => f (adjustedMotion C v t u)
  let inner : ℂ→ℂ := innerFamily f v t
  let g := collarBlend χ outer inner
  change g z≠0 ∧ g z≠1 ∧ m≤‖wirtinger (fderiv ℝ g z)‖ ∧
    ‖wirtingerBar (fderiv ℝ g z)/wirtinger (fderiv ℝ g z)‖≤_
  obtain ⟨mval,mder⟩ := matching t tD z hz
  change ‖outer z-inner z‖≤D*t^2 at mval
  change ‖deriv outer z-deriv inner z‖≤D*t^2 at mder
  have valueTime : inner z = f z+(t:ℂ)*valueJet z := rfl
  have jetDeriv : HasDerivAt valueJet (spatialJet z) z :=
    (af z hz).deriv.differentiableAt.hasDerivAt.mul (av z hz).differentiableAt.hasDerivAt
  have dInner : HasDerivAt inner (deriv f z+(t:ℂ)*spatialJet z) z :=
    HasDerivAt.add (af z hz).differentiableAt.hasDerivAt (jetDeriv.const_mul (t:ℂ))
  have dm : HasDerivAt (adjustedMotion C v t)
      ((1+(t:ℂ)*deriv v z)/((1+C*t^2:ℝ):ℂ)) z :=
    ((hasDerivAt_id z).add ((av z hz).differentiableAt.hasDerivAt.const_mul (t:ℂ))).div_const _
  have dOuter : HasDerivAt outer (deriv outer z) z :=
    ((legal t tE z hz).differentiableAt.hasDerivAt.comp z dm).differentiableAt.hasDerivAt
  have dχ : HasFDerivAt χ (fderiv ℝ χ z) z := (cutoff.differentiable one_ne_zero z).hasFDerivAt
  have wℓ : ‖wirtinger (fderiv ℝ χ z)‖≤M :=
    (wirtinger_norm_bounds _).1.trans (DχBound z hz)
  have wA : ‖wirtingerBar (fderiv ℝ χ z)‖≤M :=
    (wirtinger_norm_bounds _).2.trans (DχBound z hz)
  have valE : ‖g z-f z‖ ≤ cap t := by
    have form : g z-f z=(t:ℂ)*valueJet z+χ z*(outer z-inner z) := by
      unfold g collarBlend
      rw [valueTime]
      ring
    rw [form]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (t:ℂ) (valueJet z),norm_mul (χ z) (outer z-inner z),
      Complex.norm_real,Real.norm_eq_abs]
    have jet := mul_le_mul_of_nonneg_left ((jetVal z hz).trans (le_max_left A B)) (abs_nonneg t)
    have cut := mul_le_mul (χBound z hz) mval (norm_nonneg _) Np
    dsimp [cap]
    nlinarith [mul_nonneg Mp (mul_nonneg Dp (sq_nonneg t))]
  have derivE : ‖wirtinger (fderiv ℝ g z)-deriv f z‖ ≤ cap t := by
    have form : wirtinger (fderiv ℝ g z)-deriv f z =
        (t:ℂ)*spatialJet z+χ z*(deriv outer z-deriv inner z)+
          wirtinger (fderiv ℝ χ z)*(outer z-inner z) := by
      rw [show g=collarBlend χ outer inner from rfl,
        wirtinger_collarBlend dχ dOuter (dInner.differentiableAt.hasDerivAt),dInner.deriv]
      ring
    rw [form]
    refine (norm_add_le (_+_) _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul (t:ℂ) (spatialJet z),norm_mul (χ z) (deriv outer z-deriv inner z),
      norm_mul (wirtinger (fderiv ℝ χ z)) (outer z-inner z),Complex.norm_real,Real.norm_eq_abs]
    have jet := mul_le_mul_of_nonneg_left ((jetSp z hz).trans (le_max_right A B)) (abs_nonneg t)
    have cut := mul_le_mul (χBound z hz) mder (norm_nonneg _) Np
    have prod := mul_le_mul wℓ mval (norm_nonneg _) Mp
    dsimp [cap]
    nlinarith
  have no0 : g z≠0 := by
    intro eq
    rw [eq,zero_sub,norm_neg] at valE
    exact not_lt_of_ge ((minF z hz).trans valE) (capSmall.trans_le (min_le_left _ _))
  have no1 : g z≠1 := by
    intro eq
    rw [eq, norm_sub_rev] at valE
    exact not_lt_of_ge ((minOne z hz).trans valE)
      (capSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have wMin : m≤‖wirtinger (fderiv ℝ g z)‖ := by
    have near := derivE.trans_lt (capSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have tri := norm_sub_norm_le (deriv f z) (wirtinger (fderiv ℝ g z))
    rw [norm_sub_rev] at tri
    dsimp [m]
    linarith [minD z hz]
  exact ⟨no0,no1,wMin,
    quadratic_beltrami_on_collar dχ dOuter (dInner.differentiableAt.hasDerivAt) Mp mp wA mval wMin⟩

end
end KiwiLean.R400.FixedSchifferCollarRegularity
