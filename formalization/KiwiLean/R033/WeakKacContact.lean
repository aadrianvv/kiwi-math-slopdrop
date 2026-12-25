import KiwiLean.R033.PrefixTailPrice
import KiwiLean.R033.PackedKacContact
import KiwiLean.R033.ConditionalSeriesContact
/-! Atomless sign decisions for a limiting original coefficient series.
The only assumption on that law is the finite-prefix bound inherited from
survival. A bound on its one-site first moments is not used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal Topology

theorem weak_priced_contact_null {ν:Measure ℝ}[IsProbabilityMeasure ν]
    (H:Integrable (fun x:ℝ=>x^2) ν)(m0:(∫x,x ∂ν)=0)(m2:(∫x,x^2 ∂ν)=1)
    (μ:ProbabilityMeasure (ℕ→ℝ)){D:ℝ}(dp:0<D)(k:ℕ)
    (price:∀m:ℕ,0<m→∀E:Set (Fin m→ℝ),MeasurableSet E→
       ((μ:Measure (ℕ→ℝ)).real (seqPrefix m ⁻¹' E))^2≤D*(m:ℝ)^k*(Measure.pi (fun _:Fin m=>ν)).real E)
    (I:Set ℝ)(hI:IsCompact I){d r:ℝ}(d0:0<d)(dr:d≤r)(r1:r<1)
    (rng:∀x∈I,d≤|x| ∧ |x|≤r):
    ∀ᵐ v ∂(μ:Measure (ℕ→ℝ)),¬((∀x∈I,0≤kacSeries v x) ∧ ∃x∈I,kacSeries v x=0):=by
  obtain ⟨s,rs,s1⟩:=exists_between r1
  have r0:=d0.le.trans dr
  have s0:=r0.trans_lt rs
  let V:=Measure.infinitePi (fun _:ℕ=>ν)
  let E:=fun m=>kacNear m I (s^m)
  let B:=fun m=>seqPrefix m ⁻¹' E m
  have raw:=packed_kac_contact_decay V ν id (MeasurePreserving.id V)
       (unit_centered_nonconstant ν m0 m2) I hI d0 dr r1 rng s0.le s1 k
  have o:Tendsto (fun m:ℕ=>(m:ℝ)^k*(Measure.pi (fun _:Fin m=>ν)).real (E m)) atTop (𝓝 0):=by
    apply raw.congr'
    filter_upwards [] with m
    exact congrArg (fun x:ℝ=>(m:ℝ)^k*x) (congrArg ENNReal.toReal ((seqPrefix_iid ν m).measure_preimage (kacNear_closed m I hI _).measurableSet.nullMeasurableSet))
  have small:Tendsto (fun m:ℕ=>((μ:Measure (ℕ→ℝ)).real (B m))^2) atTop (𝓝 0):=by
    apply squeeze_zero' (Eventually.of_forall (fun n=>sq_nonneg _)) _ (by simpa only [mul_zero] using (tendsto_const_nhds (x:=D)).mul o)
    filter_upwards [eventually_gt_atTop 0] with m mp
    simpa only [←mul_assoc] using price m mp (E m) (kacNear_closed m I hI _).measurableSet
  have vanish:Tendsto (fun m:ℕ=>(μ:Measure (ℕ→ℝ)).real (B m)) atTop (𝓝 0):=by
    simpa only [Real.sqrt_sq (measureReal_nonneg (μ:=(μ:Measure (ℕ→ℝ))) (s:=_)),Real.sqrt_zero,Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp small)
  have tail:=weak_priced_kac_tail H m2 μ dp k price r0 rs s1
  filter_upwards [ae_not_eventually_small B vanish,tail] with v no h
  rintro ⟨positive,⟨x,hx,zero⟩⟩
  apply no
  filter_upwards [h] with n close
  have eq(y:ℝ):finiteKac n (seqPrefix n v) y=(kac n v).eval y:=by
    unfold finiteKac seqPrefix;rw [kac_eval,Fin.sum_univ_eq_sum_range (fun j=>v j*y^j) n]
  constructor
  · intro y hy;rw [eq]
    have Z:=abs_le.mp (close y (rng y hy).2)
    linarith only [Z.2,positive y hy]
  · refine ⟨x,hx,?_⟩
    rw [eq]
    have Z:=abs_le.mp (close x (rng x hx).2)
    rw [zero] at Z
    linarith only [Z.1]
#print axioms weak_priced_contact_null
end KiwiLean.R033
