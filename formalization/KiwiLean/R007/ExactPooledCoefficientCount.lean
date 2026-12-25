import KiwiLean.R007.ExactConjugateUnpool
import KiwiLean.R007.GlobalDeficit
/-! Genuine finite coefficient and neighboring-area extraction.
The fugacity multiplier for the second count is q, not 1, and
no parity regularity of a fixed-side sign event is asserted. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open MeasureTheory ProbabilityTheory Filter Real Set Switch
open scoped ENNReal Topology

theorem actual_area_count (q:Tilt)(n:ℕ):
    (boltzLaw q).real (atArea n)=total n*(q:ℝ)^n/normalizer q:=by
  classical
  let c:ℝ≥0∞:=(ENNReal.ofReal (normalizer q))⁻¹*ENNReal.ofReal ((q:ℝ)^n)
  have f:=finite_atArea n
  have atom (u:DurfeeCode)(hu:u∈f.toFinset):(boltzLaw q) {u}=c:=by
    rw [boltz_singleton,show u.area=n from f.mem_toFinset.mp hu]
  have H:=finite_constant_atoms (boltzLaw q) c f.toFinset atom
  rw[f.coe_toFinset] at H
  have N: (f.toFinset.card:ℝ)=total n:=by
    rw [←(atArea n).ncard_eq_toFinset_card f,←Nat.card_coe_set_eq]
    unfold total
    exact_mod_cast Nat.card_congr (codesAtSize n).symm
  rw[measureReal_def,H,ENNReal.toReal_mul,ENNReal.toReal_natCast,N]
  simp only [c,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (normalizer_pos q).le,
    ENNReal.toReal_ofReal (pow_nonneg q.property.1.le n)]
  ring

theorem actual_conjugate_count (q:Tilt)(n:ℕ):
    (boltzLaw q).real (allCuts n (fun _=>0))=good n*(q:ℝ)^n/normalizer q:=by
  have P:0<(boltzLaw q).real (atArea n):=by
    rw [actual_area_count];exact div_pos (mul_pos (total_pos n) (pow_pos q.property.1 _)) (normalizer_pos q)
  have h:=congrArg ENNReal.toReal (conjugate_conditional_probability q n)
  rw [cond_apply MeasurableSet.of_discrete,ENNReal.toReal_mul,ENNReal.toReal_inv] at h
  change (conjugateProbability n).toReal=((boltzLaw q).real (atArea n))⁻¹*(boltzLaw q).real (allCuts n (fun _=>0)) at h
  calc _ = (boltzLaw q).real (atArea n)*(conjugateProbability n).toReal :=by rw[h,←mul_assoc,mul_inv_cancel₀ P.ne',one_mul]
       _ = _ :=by rw[actual_area_count,good_eq_price];field_simp [(total_pos n).ne']

theorem literal_pooled_coefficient (q:Tilt)(n:ℕ):
    ((boltzLaw q).real (allCuts n (fun _=>0))+(boltzLaw q).real (allCuts (n+1) (fun _=>0)))/
      ((boltzLaw q).real (atArea n)*(1+(q:ℝ))) =
      ((good n+(q:ℝ)*good (n+1))/(1+(q:ℝ)))/total n:=by
  rw [actual_conjugate_count,actual_conjugate_count,actual_area_count,pow_succ]
  have qt:=q.property.1
  have den:0<1+(q:ℝ):=by linarith
  field_simp [qt.ne',den.ne',(total_pos n).ne',(normalizer_pos q).ne']

#print axioms literal_pooled_coefficient
end KiwiLean.R007.PartitionSmooth
