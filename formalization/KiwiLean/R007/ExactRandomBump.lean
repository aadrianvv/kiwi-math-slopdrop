import KiwiLean.R007.RarePrefixTranslation
import KiwiLean.R007.WingOccupation

/-! Add favourable parcels at random late ranks with weights q^(i+1).
The exact incoming density of one marked move is the ordinary (unweighted)
occupancy divided by its mean. This gives limits with a growing margin
without conditioning an occupation estimate on the rare survival event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Bump
open MeasureTheory ProbabilityTheory Finset Set Real BlockFourier
open scoped ENNReal NNReal Classical

theorem bump_range {d : ℕ} (j : Fin d) (v : ArrayPair d) :
    v ∈ range (bumpFavorable j) ↔ 0 < v.2 j := by
  constructor
  · rintro ⟨w,rfl⟩
    change 0<w.2 j+(if j=j then 1 else 0);simp
  · intro p
    refine ⟨⟨v.1,fun i=>v.2 i-(if i=j then 1 else 0)⟩,Prod.ext rfl ?_⟩
    funext i
    change v.2 i-(if i=j then 1 else 0)+(if i=j then 1 else 0)=v.2 i
    by_cases h : i=j
    · subst i;simp only [ite_true];omega
    · simp [h]

theorem single_incoming {d : ℕ} (q : Tilt) (j : Fin d) (C : Set (ArrayPair d)) :
    (q:ℝ)^(j.val+1)*(pairLaw q d).real (bumpFavorable j ⁻¹' C) =
      ∫v in C,occupied (v.2 j) ∂(pairLaw q d) := by
  let μ:=pairLaw q d
  let f:=bumpFavorable j
  have mc:MeasurableSet C:=(Set.to_countable _).measurableSet
  have mr:MeasurableSet (range f):=(Set.to_countable _).measurableSet
  have H := congrArg (fun ν:Measure (ArrayPair d)=>ν C) (bump_push_law q j)
  simp only [Measure.smul_apply,smul_eq_mul,Measure.map_apply (measurable_of_countable _) mc,
    Measure.restrict_apply mc] at H
  have Q := congrArg ENNReal.toReal H
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg q.property.1.le _)] at Q
  have e : (fun v:ArrayPair d=>occupied (v.2 j)) = (range f).indicator (fun _=> (1:ℝ)) := by
    funext v
    by_cases h : v.2 j=0
    · have r : v∉range f := by intro hv;have t:0<v.2 j:=(bump_range j v).mp hv;omega
      simp [occupied,h,Set.indicator_of_notMem r]
    · have r : v∈range f := (bump_range j v).mpr (Nat.pos_of_ne_zero h)
      simp [occupied,h,Set.indicator_of_mem r]
  rw [e,integral_indicator_const (1:ℝ) mr,smul_eq_mul,mul_one,measureReal_restrict_apply mr,inter_comm]
  exact Q

theorem marked_mass {d : ℕ} (q : Tilt) (J : Finset (Fin d)) (B C : Set (ArrayPair d))
    (U : ℝ) (map : ∀j∈J,∀v∈B,bumpFavorable j v∈C)
    (cap : ∀v∈C,count J v.2≤U) :
    center q J*(pairLaw q d).real B ≤ U*(pairLaw q d).real C := by
  let μ:=pairLaw q d
  have I (j:Fin d) : IntegrableOn (fun v:ArrayPair d=>occupied (v.2 j)) C μ := by
    apply IntegrableOn.of_bound (measure_lt_top _ _) (measurable_of_countable _).aestronglyMeasurable 1
    filter_upwards with v;rw [Real.norm_eq_abs,abs_of_nonneg (occupied_bounds _).1];exact (occupied_bounds _).2
  calc center q J*μ.real B = ∑j∈J,(q:ℝ)^(j.val+1)*μ.real B :=by unfold center;rw [Finset.sum_mul]
       _ ≤ ∑j∈J,(q:ℝ)^(j.val+1)*μ.real (bumpFavorable j ⁻¹' C) :=by
           apply sum_le_sum;intro j hj
           exact mul_le_mul_of_nonneg_left (measureReal_mono (map j hj)) (pow_nonneg q.property.1.le _)
       _ = ∑j∈J,∫v in C,occupied (v.2 j) ∂μ :=sum_congr rfl fun j _=>single_incoming q j C
       _ = ∫v in C,count J v.2 ∂μ :=by symm;exact integral_finsetSum J (fun j _=>I j)
       _ ≤ ∫_v in C,U ∂μ :=by
           apply integral_mono_ae (integrable_finsetSum J (fun j _=>I j)) (integrable_const _)
           filter_upwards [ae_restrict_mem (Set.to_countable C).measurableSet] with v hv;exact cap v hv
       _ = U*μ.real C :=by simp [mul_comm]

theorem iterated_mass {d : ℕ} (q : Tilt) (J : Finset (Fin d)) (s : ℕ)
    (F : ℕ→Set (ArrayPair d)) (U : ℝ) (hp : 0 ≤ U)
    (move : ∀r<s,∀j∈J,∀v∈F r,bumpFavorable j v∈F (r+1))
    (cap : ∀r<s,∀v∈F (r+1),count J v.2≤U) :
    center q J^s*(pairLaw q d).real (F 0) ≤ U^s*(pairLaw q d).real (F s) := by
  have pc : 0 ≤ center q J := sum_nonneg (fun _ _=>pow_nonneg q.property.1.le _)
  induction s with
  | zero=>simp
  | succ s ih=>
    have h := ih (fun r hr=>move r (by omega)) (fun r hr=>cap r (by omega))
    have step := marked_mass q J (F s) (F (s+1)) U (move s (by omega)) (cap s (by omega))
    rw [pow_succ,pow_succ]
    calc center q J^s*center q J*(pairLaw q d).real (F 0) =
           center q J*(center q J^s*(pairLaw q d).real (F 0)) :=by ring
         _ ≤ center q J*(U^s*(pairLaw q d).real (F s)) :=mul_le_mul_of_nonneg_left h pc
         _ = U^s*(center q J*(pairLaw q d).real (F s)) :=by ring
         _ ≤ U^s*(U*(pairLaw q d).real (F (s+1))) :=mul_le_mul_of_nonneg_left step (pow_nonneg hp _)
         _ = _ :=by ring

#print axioms single_incoming
#print axioms iterated_mass
end KiwiLean.R007.Switch.Bump
