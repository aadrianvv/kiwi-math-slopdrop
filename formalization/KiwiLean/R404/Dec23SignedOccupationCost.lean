import KiwiLean.R404.Dec23SignedComponentCount
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Topology

def occupationError (W:Finset Site)(p:Icc (0:ℝ) 1)(r:ℝ)(s t:ℕ)(v:ArmLabels):ℝ:=
  flippedSiteCount W p critical r v + flippedSiteCount W p critical (r/2) v + crowdedSiteCount W p s t v

theorem flipCount_integrable (W:Finset Site)(p:Icc (0:ℝ) 1)(r:ℝ):
    Integrable (flippedSiteCount W p critical r) shortcutUniformProduct:=
  integrable_finsetSum W fun z _=>(integrable_const 1).indicator (measurableSet_flippedArmFlag p critical r z)

theorem crowdCount_integrable (W:Finset Site)(p:Icc (0:ℝ) 1)(s t:ℕ):
    Integrable (crowdedSiteCount W p s t) shortcutUniformProduct:=
  integrable_finsetSum W fun z _=>(integrable_const 1).indicator (shiftedCrowdFlag_meas p s t z)

theorem integral_occupationError (W:Finset Site)(p:Icc (0:ℝ) 1)(r:ℝ)(s t:ℕ):
    (∫v,occupationError W p r s t v ∂shortcutUniformProduct)=
      (∫v,flippedSiteCount W p critical r v ∂shortcutUniformProduct)+
      (∫v,flippedSiteCount W p critical (r/2) v ∂shortcutUniformProduct)+
      ∫v,crowdedSiteCount W p s t v ∂shortcutUniformProduct:=by
  let f:=flippedSiteCount W p critical r
  let g:=flippedSiteCount W p critical (r/2)
  let h:=crowdedSiteCount W p s t
  have I:Integrable f shortcutUniformProduct:=flipCount_integrable W p r
  have J:Integrable g shortcutUniformProduct:=flipCount_integrable W p (r/2)
  have L:Integrable h shortcutUniformProduct:=crowdCount_integrable W p s t
  change (∫v,(f+g) v+h v ∂shortcutUniformProduct)=
    (∫v,f v ∂shortcutUniformProduct)+(∫v,g v ∂shortcutUniformProduct)+∫v,h v ∂shortcutUniformProduct
  rw [integral_add (I.add J) L,integral_add' I J]

theorem normalized_crowd_error {p:Icc (0:ℝ) 1}{R b K:ℝ} (rp:0<R)(bp:0<b)(pow:ArmPower p (b*R) K)
    {s t:ℕ}(s2:2≤s)(st:s≤t)(range:(t:ℝ)≤2*(b*R))(inner:(s:ℝ)≤2*b^3*R)(outer:b*R≤16*(t:ℝ))(W:Finset Site):
    R^(-volumeExponent)*(∫v,crowdedSiteCount W p s t v ∂shortcutUniformProduct)
      ≤((W.card:ℝ)/R^2)*(K^3*1024^armExponent)*b^armExponent:=by
  have H:=crowding_cubic_mesh pow s2 st range rp bp inner outer
  have alg:R^(-volumeExponent)=R^armExponent/(R^2):=by
    rw [←Real.rpow_two,←Real.rpow_sub rp];norm_num [volumeExponent,armExponent]
  rw [alg,exact_crowded_area]
  calc _ = ((W.card:ℝ)/R^2)*(R^armExponent*(siteLaw p).real (fullPlaneArm 0 (s-1)∩twinOpenAnnulus 0 s t)):=by ring
       _ ≤ _:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left H (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))


#print axioms integral_occupationError
#print axioms normalized_crowd_error
end KiwiLean.R404.Triangular.RecordCross
end
