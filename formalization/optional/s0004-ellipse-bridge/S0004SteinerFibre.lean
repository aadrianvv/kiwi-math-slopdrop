import S0004FibreComparison
import S0004EndpointMarginal
import S0004PhysicalCeilings
import S0004QuasiconcaveLimit
import Mathlib.MeasureTheory.Group.Integral

/-! Section 3: a complete conditional Steiner comparison for the *real*
rectangle integral of the *actual* selected-chain masses. Baseline deviations
are shared between both chains. Boundary points can be discarded because the
two rectangle sides have Lebesgue measure zero. -/
namespace KiwiLean.S0004
open Set Filter MeasureTheory
open scoped Pointwise
noncomputable section

variable {m : ℕ}

lemma rectangleAssignment_logconcave (x : ℕ→ℝ) (hx : StrictMono x) (H J : ℝ→ℝ) (hm : 0<m)
    (hH : ConcaveOn ℝ (Icc (x 0) (x (m+1))) H) (hJ : ConcaveOn ℝ (Icc (x 0) (x (m+1))) J)
    {t u : ℝ} (ht : t∈Icc (-1:ℝ) 1) (hu : u∈Icc (-1:ℝ) 1) {c e : ℝ} (hc : 0<c) (he : 0<e) (hce : c+e=1)
    (p q : EndpointPlane) : rectangleAssignment m x H J t p ^ c * rectangleAssignment m x H J u q ^ e ≤
      rectangleAssignment m x H J (c*t+e*u) (c • p+e • q) := by
  let R := endpointRect (endpointRadii (x 0) (x (m+1)) H J)
  by_cases hp : p∈R
  · by_cases hq : q∈R
    · dsimp only [R] at hp hq
      have hpq := endpointRect_convex _ hp hq hc.le he.le hce
      obtain ⟨pU,pV,pc,pd⟩ := physical_pair_data x hx H J hH hJ ht hp
      obtain ⟨qU,qV,qc,qd⟩ := physical_pair_data x hx H J hH hJ hu hq
      have hh := assignmentMass_logconcave x hx hm _ _ _ _ pU pV qU qV pc pd qc qd hc he hce
      have hu' : upperKnots (m:=m) x H J (c*t+e*u) (c • p+e • q)=c • upperKnots x H J t p+e • upperKnots x H J u q := by
        funext i; exact physicalUpper_blend H J _ _ _ _ _ _ _ _ _ hce
      have hl' : lowerKnots (m:=m) x H J (c*t+e*u) (c • p+e • q)=c • lowerKnots x H J t p+e • lowerKnots x H J u q := by
        funext i
        have H1 : -(c*t+e*u)=c*(-t)+e*(-u) := by ring
        have H2 : -(c • p+e • q)=c • (-p)+e • (-q) := by simp [add_comm]
        simp only [lowerKnots,upperKnots,H1,H2,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
        exact physicalUpper_blend H J _ _ _ _ _ _ _ _ _ hce
      simpa only [rectangleAssignment,indicator_of_mem hp,indicator_of_mem hq,indicator_of_mem hpq,hu',hl'] using hh
    · have hq0 : rectangleAssignment m x H J u q=0 := indicator_of_notMem hq _
      rw [hq0,Real.zero_rpow he.ne',mul_zero]; exact rectangleAssignment_nonneg ..
  · have hp0 : rectangleAssignment m x H J t p=0 := indicator_of_notMem hp _
    rw [hp0,Real.zero_rpow hc.ne',zero_mul]; exact rectangleAssignment_nonneg ..

/-- The superlevel is convex for the genuine integral restricted to the same
physical pair of endpoint samples at every value of the midpoint parameter. -/
theorem endpointAverage_quasiconcave (x : ℕ→ℝ) (hx : StrictMono x) (H J : ℝ→ℝ) (hm : 0<m)
    (hH : ConcaveOn ℝ (Icc (x 0) (x (m+1))) H) (hJ : ConcaveOn ℝ (Icc (x 0) (x (m+1))) J) :
    QuasiconcaveOn ℝ (Icc (-1:ℝ) 1) (endpointAverage m x H J) :=
  quasiconcave_endpoint_integral _ (convex_Icc ..) _ (fun t _ => rectAssignment_measurable m x H J t)
    (fun t ht => rectAssignment_integrable x hx H J hH hJ (t := t) ht) (fun t _ p => rectangleAssignment_nonneg m x H J t p)
    (fun t ht u hu _ _ hc he hce p q => rectangleAssignment_logconcave x hx H J hm hH hJ (t := t) (u := u) ht hu hc he hce p q)

lemma endpointAverage_even (m : ℕ) (x : ℕ→ℝ) (H J : ℝ→ℝ) (t :ℝ) :
    endpointAverage m x H J (-t) = endpointAverage m x H J t := by
  have hh (p : EndpointPlane) : rectangleAssignment m x H J (-t) (-p)=rectangleAssignment m x H J t p := by
    by_cases h : p∈endpointRect (endpointRadii (x 0) (x (m+1)) H J)
    · have hn := (endpointRect_neg _ _).mpr h
      simp only [rectangleAssignment,indicator_of_mem hn,indicator_of_mem h,lowerKnots,neg_neg]
      exact assignmentMass_comm ..
    · have hn := fun hh => h ((endpointRect_neg _ _).mp hh)
      simp only [rectangleAssignment,indicator_of_notMem hn,indicator_of_notMem h]
  let : (volume : Measure EndpointPlane).IsNegInvariant := ⟨by
    change Measure.map (fun p : EndpointPlane => -p) volume = volume
    have hp := Measure.map_addHaar_smul (volume : Measure EndpointPlane) (r := (-1 : ℝ)) (by norm_num)
    simpa [Module.finrank_fin_fun] using hp⟩
  unfold endpointAverage
  rw [←integral_neg_eq_self (rectangleAssignment m x H J (-t)) volume]
  simp only [hh]

/-- Fixed physical abscissae, genuine endpoint/assignment integral, no assumed
concavity, evenness, or mixed-volume identities in the comparison. -/
theorem conditional_steiner_fibre (x : ℕ→ℝ) (hx : StrictMono x) (H J : ℝ→ℝ) (hm : 0<m)
    (hH : ConcaveOn ℝ (Icc (x 0) (x (m+1))) H) (hJ : ConcaveOn ℝ (Icc (x 0) (x (m+1))) J)
    {t :ℝ} (ht : t∈Icc (-1:ℝ) 1) : endpointAverage m x H J t ≤ endpointAverage m x H J 0 :=
  (even_quasiconcave_bounds (endpointAverage_quasiconcave x hx H J hm hH hJ) (fun t _ => endpointAverage_even m x H J t) ht).2

#print axioms conditional_steiner_fibre
end
end KiwiLean.S0004
