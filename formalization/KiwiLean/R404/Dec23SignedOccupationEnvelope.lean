import KiwiLean.R404.Dec23SignedAreaPowers
import KiwiLean.R404.Dec23SignedComponentCount
import KiwiLean.R404.Dec23MicroscopicAreaPrice
import KiwiLean.R404.Dec23SignedMeshScales
/-! An actual vanishing L¹ envelope for all selected signed components in a buffered finite frame. The errors do not depend on the matching/choice of a nearcritical cluster. -/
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

/-- Uniform in *every* p in a fixed signed physical window. The majorant e(b) tends to zero; its two terms are b^(31/48) and b^(5/48). R(b)^3/2 is never confused with the microscopic lattice unit. -/
theorem signed_area_vanishing_envelope {Λ K M D:ℝ}(Λ0:0≤Λ)(K1:1≤K)(env:CriticalEnvelope M D)(four:UniformFourBoxWindow Λ K):
    ∃b₀:ℝ,0<b₀ ∧ ∃e:ℝ→ℝ,Tendsto e (𝓝[>]0) (𝓝 0) ∧ ∀b:ℝ,0<b→b≤b₀→∀ᶠ R:ℝ in atTop,
      let s:=⌈b^3*R⌉₊+1;let t:=⌊b*R/8⌋₊;
      2≤s ∧ s≤t ∧ 4*(t:ℝ)<b*R ∧ b^3*R≤((s-1:ℕ):ℝ) ∧
        ∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ))→∀W:Finset Site,
        R^(-volumeExponent)*(∫v,occupationError W p (b*R) s t v ∂shortcutUniformProduct)≤((W.card:ℝ)/R^2)*e b:=by
  obtain ⟨v,C,vp,C0,Δ⟩:=compact_microscopic_area_filter Λ0 K1 env four
  obtain ⟨w,wp,_,P⟩:=compact_endpoint_arm_power Λ0 K1 env four
  let L:=completeCoeff M D (tripleCoeff M D K)
  let B:=L^3*1024^armExponent
  let e:=fun b:ℝ=>2*C*b^(31/48:ℝ)+B*b^armExponent
  refine ⟨min v (min w (1/8)),lt_min vp (lt_min wp (by norm_num)),e,?_,?_⟩
  · have a:ContinuousAt (fun x:ℝ=>x^(31/48:ℝ)) 0:=Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
    have d:ContinuousAt (fun x:ℝ=>x^armExponent) 0:=Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num [armExponent]))
    have h:ContinuousAt e 0:=(a.const_mul (2*C)).add (d.const_mul B)
    simpa only [e,Real.zero_rpow (by norm_num:(31/48:ℝ)≠0),Real.zero_rpow (by norm_num [armExponent]:armExponent≠0),mul_zero,add_zero] using h.continuousWithinAt (s:=Ioi 0)
  intro b bp bound
  have bounds : b≤v ∧ b≤w ∧ b≤1/8 := by simpa only [le_min_iff] using bound
  obtain ⟨bv,bw,b8⟩:=bounds
  have b2p:0<b/2:=half_pos bp
  have b2v:b/2≤v:=(half_le_self bp.le).trans bv
  filter_upwards [Δ b bp bv,Δ (b/2) b2p b2v,P b bp bw,signed_mesh_scales bp b8,eventually_gt_atTop (0:ℝ)] with R F G T A rp
  let s:=⌈b^3*R⌉₊+1
  let t:=⌊b*R/8⌋₊
  obtain ⟨s2,st,room,outer,inner,buf⟩:=A
  refine ⟨s2,st,room,buf,?_⟩
  intro p near W
  have U:=F p near W
  have V:=G p near W
  have E:(b/2)*R=b*R/2:=by ring
  rw [E] at V
  have Z:=normalized_crowd_error rp bp (T p near) s2 st (by linarith only [room,mul_pos bp rp]) inner outer W
  let Y:ℝ:=(W.card:ℝ)/R^2
  have Y0:0≤Y:=div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have cut:(b/2)^(31/48:ℝ)≤b^(31/48:ℝ):=Real.rpow_le_rpow b2p.le (half_le_self bp.le) (by norm_num)
  have V':=V.trans (mul_le_mul_of_nonneg_left cut (mul_nonneg Y0 C0))
  simp only [occupationError,integral_add ((flipCount_integrable W p (b*R)).add (flipCount_integrable W p (b*R/2))) (crowdCount_integrable W p s t),
    integral_add (flipCount_integrable W p (b*R)) (flipCount_integrable W p (b*R/2)),mul_add]
  change _≤Y*(2*C*b^(31/48:ℝ)+B*b^armExponent)
  change _≤Y*B*b^armExponent at Z
  change _≤Y*C*b^(31/48:ℝ) at V' U
  linarith only [U,V',Z]

#print axioms normalized_crowd_error
#print axioms signed_area_vanishing_envelope
end KiwiLean.R404.Triangular.RecordCross
end
