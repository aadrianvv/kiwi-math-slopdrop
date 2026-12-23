import KiwiLean.R404.Dec23CriticalOneArmBand
import KiwiLean.R404.Dec23NolinPhysicalSquareBootstrap

noncomputable section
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