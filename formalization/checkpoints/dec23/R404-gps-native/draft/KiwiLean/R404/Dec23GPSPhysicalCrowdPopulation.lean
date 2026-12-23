import KiwiLean.R404.Dec23GPSPhysicalParentCharge
import KiwiLean.R404.Dec23SignedComponentCount
import KiwiLean.R404.Dec23CubicMeshCrowding

/-! Count the wrong-parent obstruction using only the actual configuration.
In particular a Skorohod coupling need only have the correct *site law* at
each mesh; it need not expose the original auxiliary i.i.d. uniform labels. -/
noncomputable section
open Real Set Filter Metric MeasureTheory Function
open scoped ENNReal Classical Topology BigOperators
namespace KiwiLean.R404.Triangular.GPSOwner
open RecordCross Pivotal

def crowdEvent (z:Site) (s t:ℕ):Set Config:=
  shiftConfig z ⁻¹' (fullPlaneArm 0 (s-1)∩twinOpenAnnulus 0 s t)
def crowdCount (W:Finset Site) (s t:ℕ) (w:Config):ℝ:=∑z∈W,(crowdEvent z s t).indicator (fun _=>(1:ℝ)) w

theorem crowd_meas (W:Finset Site) (s t:ℕ):Measurable (crowdCount W s t):=by
  unfold crowdCount
  exact Finset.measurable_fun_sum W (fun z _=>measurable_const.indicator ((meas_crowd_origin s t).preimage (Measurable.of_eval (fun i=>measurable_pi_apply (z+i)))))

theorem expected_crowd (p:Icc (0:ℝ) 1) (W:Finset Site) (s t:ℕ):
    (∫w,crowdCount W s t w ∂siteLaw p)=(W.card:ℝ)*(siteLaw p).real (fullPlaneArm 0 (s-1)∩twinOpenAnnulus 0 s t):=by
  have E (z:Site): (∫w,(crowdEvent z s t).indicator (fun _=>(1:ℝ)) w ∂siteLaw p)=
      (siteLaw p).real (fullPlaneArm 0 (s-1)∩twinOpenAnnulus 0 s t):=
    (integral_indicator_one ((meas_crowd_origin s t).preimage (measurePreserving_shiftConfig p z).measurable)).trans
      ((measurePreserving_shiftConfig p z).measureReal_preimage (meas_crowd_origin s t).nullMeasurableSet)
  unfold crowdCount
  have it (z:Site):Integrable ((crowdEvent z s t).indicator (fun _=>(1:ℝ))) (siteLaw p):=
    (integrable_const 1).indicator ((meas_crowd_origin s t).preimage (measurePreserving_shiftConfig p z).measurable)
  rw [integral_finsetSum W (fun z _=>it z)]
  simp_rw [E];simp

theorem child_count_le {W C:Finset Site} (within:C⊆W) {s t:ℕ} {w:Config}
    (bill:∀x∈C,w∈fullPlaneArm x (s-1)∩twinOpenAnnulus x s t):
    (C.card:ℝ)≤crowdCount W s t w:=by
  let f:=fun z=>(crowdEvent z s t).indicator (fun _=>(1:ℝ)) w
  have one:∀z∈C,f z=1:=by
    intro z hz
    have H:=bill z hz
    apply Set.indicator_of_mem
    exact ⟨by have A:=H.1;rwa [fullPlaneArm_eq_preimage_shift] at A,twin_annulus_to_origin H.2⟩
  have E:(C.card:ℝ)=∑z∈C,f z:=by rw [Finset.sum_congr rfl one];simp
  rw [E]
  exact Finset.sum_le_sum_of_subset_of_nonneg within (fun z _ _=>Set.indicator_nonneg (fun _ _=>zero_le_one) _)

theorem normalized_crowd_mean {p:Icc (0:ℝ) 1} {R b K:ℝ} (rp:0<R) (bp:0<b) (pow:ArmPower p (b*R) K)
    {s t:ℕ} (s2:2≤s) (st:s≤t) (range:(t:ℝ)≤2*(b*R)) (inner:(s:ℝ)≤2*b^3*R) (outer:b*R≤16*(t:ℝ))
    (W:Finset Site):
    R^(-volumeExponent)*(∫w,crowdCount W s t w ∂siteLaw p)≤((W.card:ℝ)/R^2)*(K^3*1024^armExponent)*b^armExponent:=by
  have H:=crowding_cubic_mesh pow s2 st range rp bp inner outer
  have alg:R^(-volumeExponent)=R^armExponent/(R^2):=by
    rw [←Real.rpow_two,←Real.rpow_sub rp];norm_num [volumeExponent,armExponent]
  rw [alg,expected_crowd]
  calc _ = ((W.card:ℝ)/R^2)*(R^armExponent*(siteLaw p).real (fullPlaneArm 0 (s-1)∩twinOpenAnnulus 0 s t)):=by ring
       _ ≤ _:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left H (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

#print axioms child_count_le
#print axioms normalized_crowd_mean
end KiwiLean.R404.Triangular.GPSOwner
