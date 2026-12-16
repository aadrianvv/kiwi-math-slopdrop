import KiwiLean.R400.FixedCenteredFactorTransport
import KiwiLean.R400.FixedCountAttainment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The fixed-count sharp lower bound reduces exactly to the coincidence case

Once a genuine lower bound for the coincident pair is supplied, the
attained-collision theorem rules out every better distinct unit-disk
candidate. The same proof works after the actual minimizing-center
automorphism, so it gives the pseudohyperbolic-radius lower bound.
The external comparison is explicitly visible as CoincidentUnitLower.
-/

namespace KiwiLean.R400.FixedPseudoradiusReduction

open Complex Set Metric
open FixedMarkedFactorization FixedCountAttainment FixedAttainedMarkScaling
open FixedPseudohyperbolicCenter FixedCenteredFactorTransport
open FixedLocallyUnivalentMinimizer FixedSchifferActualFeasibility

noncomputable section

theorem scale_analytic_mark_factors {R d : ℝ} {f U V : ℂ→ℂ} {a b c : ℂ}
    (dp : 0<d) (af : AnalyticOnNhd ℂ f (ball (0:ℂ) R))
    (factor : SeparatedFactors R f a b c U V) :
    AnalyticOnNhd ℂ (fun z => f ((d:ℂ)*z)) (ball (0:ℂ) (R/d)) ∧
    SeparatedFactors (R/d) (fun z => f ((d:ℂ)*z))
      (a/(d:ℂ)) (b/(d:ℂ)) (c/(d:ℂ))
      (fun z => (d:ℂ)*U ((d:ℂ)*z)) (fun z => (d:ℂ)^2*V ((d:ℂ)*z)) := by
  have nz : (d:ℂ)≠0 := ofReal_ne_zero.mpr dp.ne'
  have dNorm : ‖(d:ℂ)‖=d := by rw [norm_real,Real.norm_eq_abs,abs_of_pos dp]
  have maps (z : ℂ) (hz : z∈ball (0:ℂ) (R/d)) : (d:ℂ)*z∈ball (0:ℂ) R := by
    have h : ‖z‖<R/d := by simpa only [mem_ball,dist_zero_right] using hz
    rw [mem_ball,dist_zero_right,norm_mul,dNorm,mul_comm]
    exact (lt_div_iff₀ dp).1 h
  have coord (z : ℂ) : AnalyticAt ℂ (fun z => (d:ℂ)*z) z := analyticAt_const.mul analyticAt_id
  have exactFactor (z p : ℂ) : (d:ℂ)*(z-p/(d:ℂ))=(d:ℂ)*z-p := by field_simp [nz]
  refine ⟨fun z hz => (af _ (maps z hz)).comp (coord z),?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    exact analyticAt_const.mul ((factor.UAnalytic _ (maps z hz)).comp (coord z))
  · intro z hz
    exact analyticAt_const.mul ((factor.VAnalytic _ (maps z hz)).comp (coord z))
  · intro z hz
    exact mul_ne_zero nz (factor.UNotZero _ (maps z hz))
  · intro z hz
    exact mul_ne_zero (pow_ne_zero 2 nz) (factor.VNotZero _ (maps z hz))
  · intro z hz
    rw [factor.atZero _ (maps z hz),← exactFactor z a]
    ring
  · intro z hz
    rw [factor.atOne _ (maps z hz),← exactFactor z b,← exactFactor z c]
    ring

def CoincidentUnitLower (μ : ℝ) : Prop :=
  ∀ {f U V : ℂ→ℂ} {a b : ℂ}, UnitFactorData f a b b U V → μ≤markMax a b b

theorem centered_mark_lower_of_coincident {μ : ℝ} (mp : 0<μ) (mSmall : μ<1/39)
    (coincident : CoincidentUnitLower μ) {f U V : ℂ→ℂ} {a b c : ℂ}
    (data : UnitFactorData f a b c U V) : μ≤markMax a b c := by
  by_cases bc : b=c
  · subst c
    exact coincident data
  by_contra! less
  let R := 1/μ
  have large : 39<R := (lt_div_iff₀ mp).2 (by
    have eq := (lt_div_iff₀ (by norm_num : (0:ℝ)<39)).1 mSmall
    linarith)
  have mdNorm : ‖(μ:ℂ)‖=μ := by rw [norm_real,Real.norm_eq_abs,abs_of_pos mp]
  have small (z : ℂ) (h : ‖z‖<μ) : ‖z/(μ:ℂ)‖<1 := by
    rw [norm_div,mdNorm]
    exact (div_lt_one mp).2 h
  have aa : ‖a/(μ:ℂ)‖<1 := small a ((le_max_left _ _).trans_lt less)
  have bb : ‖b/(μ:ℂ)‖<1 := small b (((le_max_left _ _).trans (le_max_right _ _)).trans_lt less)
  have cc : ‖c/(μ:ℂ)‖<1 := small c (((le_max_right _ _).trans (le_max_right _ _)).trans_lt less)
  obtain ⟨sa,sv⟩ := scale_analytic_mark_factors mp data.analytic data.factors
  have newBC : b/(μ:ℂ)≠c/(μ:ℂ) := by
    intro eq
    have mn : (μ:ℂ)≠0 := ofReal_ne_zero.mpr mp.ne'
    apply bc
    exact ((div_eq_div_iff mn mn).1 eq |> mul_right_cancel₀ mn)
  have md := factored_distinct_marked_data large sa aa.le bb.le cc.le sv newBC
  have inside : markMax (a/(μ:ℂ)) (b/(μ:ℂ)) (c/(μ:ℂ))∈distinctMarkRadii R :=
    ⟨_,_,_,_,md,rfl⟩
  have lower : BddBelow (distinctMarkRadii R) := by
    refine ⟨0,?_⟩
    rintro _ ⟨g,x,y,z,_,rfl⟩
    exact (norm_nonneg _).trans (le_max_left _ _)
  have infSmall : sInf (distinctMarkRadii R)<1 :=
    (csInf_le lower inside).trans_lt (max_lt aa (max_lt bb cc))
  obtain ⟨g,E,H,x,y,_,maxEq,_,_,_,ag,fg⟩ :=
    actual_distinct_infimum_attained_at_collision large ⟨_,inside⟩
  have dpos : 0<R := one_div_pos.mpr mp
  obtain ⟨newAnalytic,newFactors⟩ := scale_analytic_mark_factors dpos ag fg
  rw [div_self dpos.ne'] at newAnalytic newFactors
  have Rnorm : ‖(R:ℂ)‖=R := by rw [norm_real,Real.norm_eq_abs,abs_of_pos dpos]
  have smallUnit (z : ℂ) (hz : ‖z‖<1) : ‖z/(R:ℂ)‖<μ := by
    rw [norm_div,Rnorm]
    apply (div_lt_iff₀ dpos).2
    have eq : μ*R=1 := by dsimp [R]; field_simp [mp.ne']
    rwa [eq]
  have oldx : ‖x‖<1 := (le_max_left _ _).trans_lt (maxEq ▸ infSmall)
  have oldy : ‖y‖<1 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (maxEq ▸ infSmall)
  have smallX := smallUnit x oldx
  have smallY := smallUnit y oldy
  have mOne : μ<1 := mSmall.trans (by norm_num)
  have shifted : UnitFactorData (fun z => g ((R:ℂ)*z)) (x/(R:ℂ)) (y/(R:ℂ)) (y/(R:ℂ))
      (fun z => (R:ℂ)*E ((R:ℂ)*z)) (fun z => (R:ℂ)^2*H ((R:ℂ)*z)) :=
    ⟨newAnalytic,smallX.trans mOne,smallY.trans mOne,smallY.trans mOne,newFactors⟩
  exact (not_lt_of_ge (coincident shifted)) (max_lt smallX (max_lt smallY smallY))

theorem pseudoMarkRadius_lower_of_coincident {μ : ℝ} (mp : 0<μ) (mSmall : μ<1/39)
    (coincident : CoincidentUnitLower μ) {f U V : ℂ→ℂ} {a b c : ℂ}
    (data : UnitFactorData f a b c U V) : μ≤pseudoMarkRadius a b c := by
  obtain ⟨k,hk,minimum,_⟩ := exists_center_attaining_pseudoMarkRadius data.markA data.markB data.markC
  have kn : ‖k‖<1 := by simpa only [mem_ball,dist_zero_right] using hk
  rw [← minimum]
  exact centered_mark_lower_of_coincident mp mSmall coincident (unit_factor_data_centered data kn)

theorem coalesced_of_centered_optimal_of_coincident {μ : ℝ} (mp : 0<μ) (mSmall : μ<1/39)
    (coincident : CoincidentUnitLower μ) {f U V : ℂ→ℂ} {a b c : ℂ}
    (data : UnitFactorData f a b c U V) (attains : markMax a b c=μ) : b=c := by
  by_contra bc
  let R := 1/μ
  have large : 39<R := (lt_div_iff₀ mp).2 (by
    have e := (lt_div_iff₀ (by norm_num : (0:ℝ)<39)).1 mSmall
    linarith)
  have Rpos : 0<R := one_div_pos.mpr mp
  have muN : ‖(μ:ℂ)‖=μ := by rw [norm_real,Real.norm_eq_abs,abs_of_pos mp]
  have normBound (z : ℂ) (h : ‖z‖≤μ) : ‖z/(μ:ℂ)‖≤1 := by
    rw [norm_div,muN]
    exact (div_le_one mp).2 h
  have ba : ‖a‖≤μ := (le_max_left _ _).trans_eq attains
  have bb : ‖b‖≤μ := ((le_max_left _ _).trans (le_max_right _ _)).trans_eq attains
  have bC : ‖c‖≤μ := ((le_max_right _ _).trans (le_max_right _ _)).trans_eq attains
  obtain ⟨af,factors⟩ := scale_analytic_mark_factors mp data.analytic data.factors
  have bcScaled : b/(μ:ℂ)≠c/(μ:ℂ) := by
    intro e
    have nz : (μ:ℂ)≠0 := ofReal_ne_zero.mpr mp.ne'
    exact bc (mul_right_cancel₀ nz ((div_eq_div_iff nz nz).1 e))
  have candidate := factored_distinct_marked_data large af (normBound a ba) (normBound b bb)
    (normBound c bC) factors bcScaled
  have minimum : NoBetterCompetitor R := by
    intro j x y z jData xlt ylt zlt
    obtain ⟨J,K,jf⟩ := exists_separated_mark_factors jData
    obtain ⟨ja,jFact⟩ := scale_analytic_mark_factors Rpos jData.analytic jf
    rw [div_self Rpos.ne'] at ja jFact
    have Rnorm : ‖(R:ℂ)‖=R := by rw [norm_real,Real.norm_eq_abs,abs_of_pos Rpos]
    have small (w : ℂ) (hw : ‖w‖<1) : ‖w/(R:ℂ)‖<μ := by
      rw [norm_div,Rnorm]
      apply (div_lt_iff₀ Rpos).2
      have eq : μ*R=1 := by dsimp [R]; field_simp [mp.ne']
      rwa [eq]
    have one : μ<1 := mSmall.trans (by norm_num)
    have ux := small x xlt
    have uy := small y ylt
    have uz := small z zlt
    have data' : UnitFactorData (fun w => j ((R:ℂ)*w)) (x/(R:ℂ)) (y/(R:ℂ)) (z/(R:ℂ))
        (fun w => (R:ℂ)*J ((R:ℂ)*w)) (fun w => (R:ℂ)^2*K ((R:ℂ)*w)) :=
      ⟨ja,ux.trans one,uy.trans one,uz.trans one,jFact⟩
    exact (not_lt_of_ge (centered_mark_lower_of_coincident mp mSmall coincident data'))
      (max_lt ux (max_lt uy uz))
  exact no_distinct_minimizer_actual_schiffer candidate minimum

/-- Every unit-disk extremizer at the comparison value coalesces, with no
uniqueness premise and no assumed minimizing pseudodisk center. -/
theorem coalesced_of_pseudoMarkRadius_eq {μ : ℝ} (mp : 0<μ) (mSmall : μ<1/39)
    (coincident : CoincidentUnitLower μ) {f U V : ℂ→ℂ} {a b c : ℂ}
    (data : UnitFactorData f a b c U V) (optimum : pseudoMarkRadius a b c=μ) : b=c := by
  obtain ⟨k,hk,minimum,_⟩ := exists_center_attaining_pseudoMarkRadius data.markA data.markB data.markC
  have kn : ‖k‖<1 := by simpa only [mem_ball,dist_zero_right] using hk
  have same := coalesced_of_centered_optimal_of_coincident mp mSmall coincident
    (unit_factor_data_centered data kn) (minimum.trans optimum)
  exact (diskMove_inverse kn data.markB).symm.trans
    ((congrArg (diskMove (-k)) same).trans (diskMove_inverse kn data.markC))

end
end KiwiLean.R400.FixedPseudoradiusReduction
