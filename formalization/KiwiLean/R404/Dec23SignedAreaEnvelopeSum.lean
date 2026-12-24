import KiwiLean.R404.Dec23SignedOccupationCost
import KiwiLean.R404.Dec23SignedMeshScales
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Topology

def SignedAreaEnvelope (Λ:ℝ):Prop:=
  ∃b₀:ℝ,0<b₀ ∧ ∃e:ℝ→ℝ,Tendsto e (𝓝[>]0) (𝓝 0) ∧ ∀b:ℝ,0<b→b≤b₀→∀ᶠ R:ℝ in atTop,
      let s:=⌈b^3*R⌉₊+1;let t:=⌊b*R/8⌋₊;
      2≤s ∧ s≤t ∧ 4*(t:ℝ)<b*R ∧ b^3*R≤((s-1:ℕ):ℝ) ∧
        ∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ))→∀W:Finset Site,
        R^(-volumeExponent)*(∫v,occupationError W p (b*R) s t v ∂shortcutUniformProduct)≤((W.card:ℝ)/R^2)*e b

theorem signed_envelope_of_local_prices {Λ L v w C:ℝ}(vp:0<v)(wp:0<w)(C0:0≤C)
    (Δ:∀b:ℝ,0<b→b≤v→∀ᶠ R:ℝ in atTop,∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ))→∀W:Finset Site,
        R^(-volumeExponent)*(∫u,flippedSiteCount W p critical (b*R) u ∂shortcutUniformProduct)≤((W.card:ℝ)/R^2)*C*b^(31/48:ℝ))
    (P:∀b:ℝ,0<b→b≤w→∀ᶠ R:ℝ in atTop,∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ))→ArmPower p (b*R) L):SignedAreaEnvelope Λ:=by
  let B:=L^3*1024^armExponent
  let e:=fun b:ℝ=>2*C*b^(31/48:ℝ)+B*b^armExponent
  refine ⟨min v (min w (1/8)),lt_min vp (lt_min wp (by norm_num)),e,?_,?_⟩
  · have a:ContinuousAt (fun x:ℝ=>x^(31/48:ℝ)) 0:=Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
    have d:ContinuousAt (fun x:ℝ=>x^armExponent) 0:=Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num [armExponent]))
    have h:ContinuousAt e 0:=(a.const_mul (2*C)).add (d.const_mul B)
    simpa only [e,Real.zero_rpow (by norm_num:(31/48:ℝ)≠0),Real.zero_rpow (by norm_num [armExponent]:armExponent≠0),mul_zero,add_zero] using (h.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))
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
  change R^(-volumeExponent)*(∫v,occupationError W p (b*R) s t v ∂shortcutUniformProduct)≤Y*(2*C*b^(31/48:ℝ)+B*b^armExponent)
  rw [integral_occupationError,mul_add,mul_add]
  change _≤Y*B*b^armExponent at Z
  change _≤Y*C*b^(31/48:ℝ) at V' U
  calc _ ≤ (Y*C*b^(31/48:ℝ)+Y*C*b^(31/48:ℝ))+Y*B*b^armExponent:=add_le_add (add_le_add U V') Z
       _ = _:=by ring

#print axioms signed_envelope_of_local_prices
end KiwiLean.R404.Triangular.RecordCross
end
