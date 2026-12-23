import KiwiLean.R404.Dec23MicroscopicArmFlags
import KiwiLean.R404.Dec23FourArmFisherBootstrap
import KiwiLean.R404.Dec23UniformFisherWindow
/-! Genuine L¹ transfer of microscopic occupied-area filters on both halves of the whole signed scaling window. No passing assumption about the area of nearcritical components is inserted. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped Topology ENNReal

theorem physical_clipped_arm_count_price {p:Icc (0:ℝ) 1} {R b K M D Λ:ℝ} (rp:0<R)(bp:0<b)(big:65536≤b*R)
    (env:CriticalEnvelope M D) (K1:1≤K) (ready:FourReady p (b*R) K M D)
    (near:|(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ))) (W:Finset Site):
    R^armExponent*(∫v,flippedSiteCount W p critical (b*R) v ∂shortcutUniformProduct)≤
      (W.card:ℝ)*(Λ*pivotalSumConstant (completeCoeff M D (tripleCoeff M D K))*b^(31/48:ℝ)):=by
  let B:=pivotalSumConstant (completeCoeff M D (tripleCoeff M D K))
  have V1:1≤tripleCoeff M D K:=K1.trans (tripleCoeff_ge K1 M D)
  have B0:0≤B:=pivotalSumConstant_nonneg ((zero_le_one.trans V1).trans (completeCoeff_ge _ _ _))
  have E:=ready.scaled_disk_error env K1 (q:=p) le_rfl big le_rfl
  change |(b*R)^armExponent*euclideanArmProb p (b*R)-(b*R)^armExponent*euclideanArmProb critical (b*R)|≤
    |(p:ℝ)-(critical:ℝ)|*(B*(b*R)^(3/4:ℝ)) at E
  let Δ:=|euclideanArmProb p (b*R)-euclideanArmProb critical (b*R)|
  have cut:(b^armExponent)*(R^armExponent*Δ)≤Λ*B*b^(3/4:ℝ):=by
    rw [←mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg (mul_pos bp rp).le _)] at E
    calc b^armExponent*(R^armExponent*Δ) = (b*R)^armExponent*Δ:=by rw [Real.mul_rpow bp.le rp.le];ring
         _ ≤ |(p:ℝ)-(critical:ℝ)|*(B*(b*R)^(3/4:ℝ)):=E
         _ ≤ (Λ*R^(-(3/4:ℝ)))*(B*(b*R)^(3/4:ℝ)):=mul_le_mul_of_nonneg_right near (mul_nonneg B0 (Real.rpow_nonneg (mul_pos bp rp).le _))
         _ = _ := by rw [Real.mul_rpow bp.le rp.le,Real.rpow_neg rp.le];field_simp [(Real.rpow_pos_of_pos rp (3/4:ℝ)).ne']
  have scale:b^armExponent*b^(31/48:ℝ)=b^(3/4:ℝ):=by
    rw [←Real.rpow_add bp,show armExponent+31/48=3/4 by norm_num [armExponent]]
  have small:R^armExponent*Δ≤Λ*B*b^(31/48:ℝ):=by
    apply (le_of_mul_le_mul_left · (Real.rpow_pos_of_pos bp armExponent))
    rw [show b^armExponent*(Λ*B*b^(31/48:ℝ))=Λ*B*(b^armExponent*b^(31/48:ℝ)) by ring,scale]
    exact cut
  rw [exact_flipped_site_expectation]
  change R^armExponent*((W.card:ℝ)*Δ)≤(W.card:ℝ)*(Λ*B*b^(31/48:ℝ))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)

/-- Constants are common to every small b and every parameter in the compact signed physical window. Deterioration of microscopic arm filters as b→0 is overcome by the strict gain 31/48. -/
theorem compact_microscopic_area_filter {Λ K M D:ℝ} (Λ0:0≤Λ)(K1:1≤K) (env:CriticalEnvelope M D) (four:UniformFourBoxWindow Λ K):
    ∃b₀ C:ℝ,0<b₀ ∧ 0≤C ∧ ∀b:ℝ,0<b→b≤b₀→∀ᶠ R:ℝ in atTop,∀p:Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ))→∀W:Finset Site,
      R^(-volumeExponent)*(∫v,flippedSiteCount W p critical (b*R) v ∂shortcutUniformProduct)
      ≤((W.card:ℝ)/R^2)*C*b^(31/48:ℝ):=by
  let B:=pivotalSumConstant (completeCoeff M D (tripleCoeff M D K))
  have BV:1≤tripleCoeff M D K:=K1.trans (tripleCoeff_ge K1 M D)
  have B0:0≤B:=pivotalSumConstant_nonneg ((zero_le_one.trans BV).trans (completeCoeff_ge _ _ _))
  obtain ⟨v,vp,v1,pay⟩:=finite_radius_budget B0 Λ0 (show (0:ℝ)<1 by norm_num) zero_lt_one
  refine ⟨v,Λ*B,vp,mul_nonneg Λ0 B0,?_⟩
  intro b bp bv
  have decay:Tendsto (fun R:ℝ=>Λ*R^(-(3/4:ℝ))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<3/4)).const_mul Λ
  filter_upwards [four,((tendsto_const_mul_atTop_of_pos bp).mpr tendsto_id).eventually_ge_atTop (65536:ℝ),
    decay.eventually (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num)),eventually_gt_atTop (0:ℝ)] with R raw large tiny rp p near W
  have budget:|(p:ℝ)-(critical:ℝ)|*(B*(b*R)^(3/4:ℝ))≤1:=by
    calc _ ≤ (Λ*R^(-(3/4:ℝ)))*(B*(b*R)^(3/4:ℝ)):=mul_le_mul_of_nonneg_right near (mul_nonneg B0 (Real.rpow_nonneg (mul_pos bp rp).le _))
         _ = Λ*B*b^(3/4:ℝ):=by rw [Real.mul_rpow bp.le rp.le,Real.rpow_neg rp.le];field_simp [(Real.rpow_pos_of_pos rp (3/4:ℝ)).ne']
         _ ≤ Λ*B*v^(3/4:ℝ):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow bp.le bv (by norm_num)) (mul_nonneg Λ0 B0)
         _ ≤1:=pay
  have ready:FourReady p (b*R) K M D:=by
    refine ⟨near.trans tiny.le,budget,?_⟩
    intro q cl
    exact (raw q ((closer (q:=q) (p:=p) ⟨cl.1.le,cl.2.le⟩).trans near)).mono
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (bv.trans v1) rp.le)
  have H:=physical_clipped_arm_count_price rp bp large env K1 ready near W
  have alg:R^(-volumeExponent)=R^armExponent/(R^2):=by
    rw [←Real.rpow_two,←Real.rpow_sub rp]
    norm_num [volumeExponent,armExponent]
  rw [alg]
  calc _ = (R^armExponent*(∫v,flippedSiteCount W p critical (b*R) v ∂shortcutUniformProduct))/(R^2):=by ring
       _ ≤ ((W.card:ℝ)*(Λ*B*b^(31/48:ℝ)))/(R^2):=div_le_div_of_nonneg_right H (sq_nonneg _)
       _ = _:=by ring

#print axioms physical_clipped_arm_count_price
#print axioms compact_microscopic_area_filter
end KiwiLean.R404.Triangular.RecordCross
end

