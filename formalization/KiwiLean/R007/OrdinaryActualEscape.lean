import KiwiLean.R007.OrdinaryIntegerEscape
import KiwiLean.R007.ExactTemperaturePrices

/-! Specialize the deterministic continuous escape inclusion to the
actual finite Gibbs pair rather than an arbitrary integer-sign
function. The last discrete gap really is constant; the Gaussian
reference is NOT made constant on the last cell. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real Set Filter MeasureTheory ProbabilityTheory Finset
open KiwiLean.R007.BlockFourier.Temperature KiwiLean.R007.Switch
open scoped ENNReal Topology

theorem last_capped_gap (m:ℕ)(v:Fin m→ℕ):cappedMass (m+1) v=cappedMass m v:=by
  unfold cappedMass
  apply sum_congr rfl
  intro i _
  rw [min_eq_right (by omega: i.val+1≤m+1),
      min_eq_right (by omega: i.val+1≤m)]

theorem last_true_gap (m:ℕ)(v:ArrayPair m):rdgap (m+1) v=rdgap m v:=by
  unfold rdgap
  rw [last_capped_gap,last_capped_gap]

def actualUnscaledSign {Ω:Type*}{m:ℕ}(M:ℝ)(F:Ω→ArrayPair m)(k:ℕ)(z:Ω):ℝ :=
  -rdgap k (F z)/(2*M)

theorem true_original_integer_signs {Ω:Type*}{m:ℕ}(M:ℝ)(mp:0<M)(F:Ω→ArrayPair m):
    originalIntegerSigns m (actualUnscaledSign M F) = F ⁻¹' event m:=by
  ext z
  change (∀k,1≤k→k≤m→-rdgap k (F z)/(2*M)≤0) ↔ F z∈event m
  rw [accepted_iff]
  have p:0<2*M:=by positivity
  constructor
  · intro h k km
    by_cases h0:k=0
    · subst k;simp [rdgap,cappedMass]
    · have R: -rdgap k (F z)≤0:=by
        simpa only [zero_mul] using (div_le_iff₀ p).mp (h k (by omega) km)
      linarith
  · intro h k _ km
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h k km)) p.le

theorem actual_signs_escape_subset {Ω:Type*}{m:ℕ}(mp:0<m){M:ℝ}(Mp:0<M)(η w:ℝ)
    (en:0≤η)(wp:0≤w)(F:Ω→ArrayPair m)(U:ℝ→Ω→ℝ):
    (F ⁻¹' event m) \ continuousSoftWall m η ((2*exp (η*log 2)+1)*w) U ⊆
      integerCouplingBad m η w (actualUnscaledSign M F) U ∪ interpolationBad m η w U:=by
  rw [←true_original_integer_signs M Mp F]
  apply signs_escape_subset_local_errors m mp η w en wp
  intro z;unfold actualUnscaledSign;rw [last_true_gap]

theorem actual_escape_price {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)[IsFiniteMeasure ν]
    {m:ℕ}(mp:0<m){M:ℝ}(Mp:0<M)(η w:ℝ)(en:0≤η)(wp:0≤w)
    (F:Ω→ArrayPair m)(U:ℝ→Ω→ℝ){c d:ℝ}
    (i:ν.real (integerCouplingBad m η w (actualUnscaledSign M F) U)≤c)
    (j:ν.real (interpolationBad m η w U)≤d):
    ν.real ((F ⁻¹' event m) \ continuousSoftWall m η ((2*exp (η*log 2)+1)*w) U)≤c+d:=by
  apply (measureReal_mono (actual_signs_escape_subset mp Mp η w en wp F U) (measure_ne_top _ _)).trans
  exact (measureReal_union_le ..).trans (add_le_add i j)
theorem physical_wall_is_log_wall {Ω:Type*}(m:ℕ)(η D:ℝ)(U:ℝ→Ω→ℝ):
    continuousSoftWall m η D (fun y z=>U (log y) z) =
      {z|∀t∈Icc 0 (log ((m:ℝ)+1)),U t z≤
        D*exp (-η*endDepth (log ((m:ℝ)+1)) t)}:=by
  ext z
  constructor
  · intro h t ht
    have H:exp t∈Icc 1 ((m:ℝ)+1):=by
      constructor
      · simpa only [exp_zero] using exp_le_exp.mpr ht.1
      · exact (le_log_iff_exp_le (by positivity)).mp ht.2
    simpa only [log_exp] using h (exp t) H
  · intro h y hy
    have yp:0<y:=zero_lt_one.trans_le hy.1
    have T:log y∈Icc 0 (log ((m:ℝ)+1)):=⟨log_nonneg hy.1,log_le_log yp hy.2⟩
    exact h (log y) T

theorem actual_signs_queried_escape_subset {Ω:Type*}{m:ℕ}(mp:0<m){M:ℝ}(Mp:0<M)(η w:ℝ)
    (en:0≤η)(wp:0≤w)(F:Ω→ArrayPair m)(U:ℝ→Ω→ℝ)(Q:Set ℝ):
    (F ⁻¹' event m) \ queriedSoftWall m η ((2*exp (η*log 2)+1)*w) U Q ⊆
      integerCouplingBad m η w (actualUnscaledSign M F) U ∪ queriedInterpolationBad m η w U Q:=by
  rw [←true_original_integer_signs M Mp F]
  apply signs_queried_escape_subset_local_errors m mp η w en wp
  intro z;unfold actualUnscaledSign;rw [last_true_gap]

theorem actual_queried_escape_price {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)[IsFiniteMeasure ν]
    {m:ℕ}(mp:0<m){M:ℝ}(Mp:0<M)(η w:ℝ)(en:0≤η)(wp:0≤w)
    (F:Ω→ArrayPair m)(U:ℝ→Ω→ℝ)(Q:Set ℝ){c d:ℝ}
    (i:ν.real (integerCouplingBad m η w (actualUnscaledSign M F) U)≤c)
    (j:ν.real (queriedInterpolationBad m η w U Q)≤d):
    ν.real ((F ⁻¹' event m) \ queriedSoftWall m η ((2*exp (η*log 2)+1)*w) U Q)≤c+d:=by
  apply (measureReal_mono (actual_signs_queried_escape_subset mp Mp η w en wp F U Q) (measure_ne_top _ _)).trans
  exact (measureReal_union_le ..).trans (add_le_add i j)
theorem queried_wall_is_log_wall {Ω:Type*}(m:ℕ)(η D:ℝ)(U:ℝ→Ω→ℝ)(S:Set ℝ):
    queriedSoftWall m η D (fun y z=>U (log y) z) (exp '' S) =
      {z|∀t∈Icc 0 (log ((m:ℝ)+1)),t∈S→U t z≤
        D*exp (-η*endDepth (log ((m:ℝ)+1)) t)}:=by
  ext z
  constructor
  · intro h t ht hs
    have H:exp t∈Icc 1 ((m:ℝ)+1):=by
      constructor
      · simpa only [exp_zero] using exp_le_exp.mpr ht.1
      · exact (le_log_iff_exp_le (by positivity)).mp ht.2
    simpa only [log_exp] using h (exp t) H ⟨t,hs,rfl⟩
  · intro h y hy hS
    have yp:0<y:=zero_lt_one.trans_le hy.1
    have T:log y∈Icc 0 (log ((m:ℝ)+1)):=⟨log_nonneg hy.1,log_le_log yp hy.2⟩
    obtain ⟨t,ht,eq⟩:=hS
    have hs:log y∈S:=by rw [←eq,log_exp];exact ht
    exact h (log y) T hs

#print axioms actual_queried_escape_price
#print axioms queried_wall_is_log_wall
#print axioms actual_escape_price
#print axioms physical_wall_is_log_wall
end KiwiLean.R007.Gaussian
