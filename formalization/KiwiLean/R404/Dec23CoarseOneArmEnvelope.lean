import KiwiLean.R404.Dec23NolinPhysicalSquareBootstrap
/-! The physical four/six stopping argument needs only two-sided
critical one-arm power order, not an amplitude, rate, or even a
limiting prefactor for the one-arm probability. The uniform annular
circuit factor here is the established fair lattice theorem. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Pivotal
open Real Set Filter MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem critical_envelope_from_two_sided_order {a₀ B:ℝ} (a0:0<a₀)
    (band:∀ᶠ u:ℝ in atTop, a₀≤u^armExponent*diskProb u ∧ u^armExponent*diskProb u≤B):
    ∃ M D:ℝ,CriticalEnvelope M D:=by
  obtain ⟨q,qp,circ⟩:=RecordCross.critical_wired_annular_circuits
  obtain ⟨x,hx⟩:=eventually_atTop.1 band
  let d := max x 65536
  have d0 : 65536 ≤ d := le_max_right _ _
  have dp : 0 < d := by linarith
  have a : 0 ≤ armExponent := by norm_num [armExponent]
  refine ⟨max (d^armExponent) B,a₀*d^(-armExponent)*q,?_,?_,?_,?_⟩
  · exact (Real.rpow_le_rpow (by norm_num) d0 a).trans (le_max_left _ _)
  · exact mul_pos (mul_pos a0 (Real.rpow_pos_of_pos dp _)) qp
  · intro u hu
    by_cases small : u ≤ d
    · have le : euclideanArmProb critical u ≤ 1 := measureReal_le_one
      exact (mul_le_of_le_one_right (Real.rpow_nonneg hu.le _) le).trans
        ((Real.rpow_le_rpow hu.le small a).trans (le_max_left _ _))
    exact (hx u ((le_max_left x 65536).trans (not_le.mp small).le )).2.trans (le_max_right _ _)
  intro s hs
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have sp : 0 < (s:ℝ) := zero_lt_one.trans_le s1
  have sd := mul_pos dp sp
  have low := (hx (d*s) ((le_max_left x 65536).trans (le_mul_of_one_le_right dp.le s1))).1
  have contain : {ω | EuclideanArm (d*s) ω} ⊆ fullPlaneArm 0 (20*s+1) := by
    rintro ω ⟨z,hz,far⟩
    refine ⟨z,?_,mem_originCluster_iff_walk.mp hz⟩
    have le : 20*(s:ℝ) + 1 ≤ (latticeDist 0 z:ℝ) := by
      linarith only [s1,mul_le_mul_of_nonneg_right d0 sp.le,far,
        euclideanRadius_le_two_latticeDist_zero z]
    exact_mod_cast le
  have point : a₀*d^(-armExponent)*(s:ℝ)^(-armExponent) ≤
      (siteLaw critical).real (fullPlaneArm 0 (20*s+1)) := by
    refine le_trans ?_ (measureReal_mono (μ := siteLaw critical) contain (measure_ne_top _ _))
    rw [mul_assoc,← Real.mul_rpow dp.le sp.le,Real.rpow_neg sd.le,← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos sd _)).2 (by rw [mul_comm];exact low)
  rw [mul_right_comm _ (q)]
  exact mul_le_mul point (circ s (by omega)) (by positivity) measureReal_nonneg


#print axioms critical_envelope_from_two_sided_order
end KiwiLean.R404.Triangular.Pivotal

namespace KiwiLean.R404.Triangular.Nolin
open Real Set Filter MeasureTheory KiwiLean.R398.Arm Pivotal RectPivotal
open scoped ENNReal Classical Topology

theorem square_russo_of_onearm_order {a B:ℝ}(ap:0<a)
    (band:∀ᶠ u:ℝ in atTop,a≤u^armExponent*diskProb u ∧ u^armExponent*diskProb u≤B)
    (K:ℝ)(K1:1≤K):∃M C:ℝ,0≤M ∧ 0<C ∧ LocalSquareRusso K M C:=by
  obtain ⟨M,D,env⟩:=critical_envelope_from_two_sided_order ap band
  let A:=tripleCoeff M D K
  let B:=pivotalSumConstant (completeCoeff M D A)
  have A1:1≤A:=K1.trans (tripleCoeff_ge K1 M D)
  refine ⟨B,rectRussoConstant A,pivotalSumConstant_nonneg
    ((zero_le_one.trans A1).trans (completeCoeff_ge _ _ _)),
    rectRussoConstant_pos (zero_lt_one.trans_le A1),?_⟩
  intro p n np δRange small four
  have ready:FourReady (minority p) ((n:ℝ)/2) K M D:=by
    refine ⟨(minor_dist p).le.trans δRange,?_,?_⟩
    · simpa only [minor_dist] using small
    intro q hq x k kp limit
    have rk:(k:ℝ)≤n:=by linarith only [limit]
    exact four q hq x k kp (by exact_mod_cast rk)
  have drift:=rect_crossing_probability_difference np np (by omega) (by omega) critical (minority p)
    (K:=A) (fun u hu=>ready.rectangle env K1 (q:=minority p) le_rfl hu
      (by rw [max_self];linarith : (((max n n):ℕ):ℝ) ≤ 2*((n:ℝ)/2)))
  simpa only [minor_dist,max_self] using drift


#print axioms square_russo_of_onearm_order
end KiwiLean.R404.Triangular.Nolin