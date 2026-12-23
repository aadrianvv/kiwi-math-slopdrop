import KiwiLean.R404.Dec23GPSCenteredRiskCore
import KiwiLean.R404.Dec23GPSMacroRadius

/-! The interaction budget is shared by any geometric probe in the same
mesh frame, not multiplied by its number of tags or by observation times. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSLocal GPSMarks

theorem finite_frame_price (W:Finset Site) (q:Bias) (keep:Config→Set Site) (k t:ℕ)
    (includes:∀i∈W,∀w,physicalArms i k w→i∈keep w)
    {R A L b:ℝ} (rp:0<R) (sites:(W.card:ℝ)≤A*R^2) (clock:q.val*R^(3/4:ℝ)≤L)
    (one:R^(5/4:ℝ)*originRisk k t q≤b):
    q.val*(∑z:W,((siteLaw half).prod (siteLaw q)).real (angularRisk z t keep))≤(A*L)*b:=by
  let v:=originRisk k t q
  have v0:0≤v:=measureReal_nonneg
  have a0:0≤A:=(nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans sites) (sq_pos_of_pos rp))
  have L0:0≤L:=(mul_nonneg q.property.1 (Real.rpow_nonneg rp.le _)).trans clock
  have pre:(∑z:W,((siteLaw half).prod (siteLaw q)).real (angularRisk z t keep))≤W.card*v:=by
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun (z:W) _=>origin_domination (i:=z.val) q (includes z z.prop))).trans_eq
    simp [v]
  have H: q.val*((W.card:ℝ)*v)≤q.val*((A*R^2)*v):=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sites v0) q.property.1
  have E:R^(3/4:ℝ)*R^(5/4:ℝ)=R^2:=by rw [←Real.rpow_add rp];norm_num
  have eq:q.val*((A*R^2)*v)=A*((q.val*R^(3/4:ℝ))*(R^(5/4:ℝ)*v)):=by rw [←E];ring
  exact ((mul_le_mul_of_nonneg_left pre q.property.1).trans (H.trans_eq eq)).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul clock one (mul_nonneg (Real.rpow_nonneg rp.le _) v0) L0) a0).trans_eq (by ring))

theorem vanish_on_frames (W:ℝ→Finset Site) (q:ℝ→Bias) (keep:ℝ→ℝ→Config→Set Site)
    {A L:ℝ} (a0:0≤A) (L0:0≤L) (sites:∀ᶠ R in atTop,((W R).card:ℝ)≤A*R^2)
    (clock:∀ᶠ R in atTop,(q R).val*R^(3/4:ℝ)≤L)
    (incl:∀e>0,∀ᶠ R in atTop,∀i w,physicalArms i (microRadius e R) w→i∈keep e R w)
    (single:∀r>0,∀b>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R in atTop,R^(5/4:ℝ)*originRisk (microRadius e R) (macroRadius r R) (q R)≤b):
    ∀r>0,∀δ>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R in atTop,(q R).val*(∑z:W R,
      ((siteLaw half).prod (siteLaw (q R))).real (angularRisk z (macroRadius r R) (keep e R)))≤δ:=by
  intro r rr δ dp
  let b:=δ/(A*L+1)
  have nn:0≤A*L:=mul_nonneg a0 L0
  have bp:0<b:=div_pos dp (by linarith only [nn])
  filter_upwards [single r rr b bp,self_mem_nhdsWithin] with e one ep
  filter_upwards [one,incl e ep,sites,clock,eventually_gt_atTop (0:ℝ)] with R o keepok s cl rp
  apply (finite_frame_price (W R) (q R) (keep e R) _ _ (fun i _=>keepok i) rp s cl o).trans
  change A*L*(δ/(A*L+1))≤δ
  rw [←mul_div_assoc,div_le_iff₀ (by linarith only [nn] : 0<A*L+1)]
  nlinarith only [dp]

#print axioms finite_frame_price
#print axioms vanish_on_frames
end KiwiLean.R404.Triangular.GPSPlane
