import KiwiLean.R007.PhysicalSeamIdentity
/-! Bind the actual integer and noninteger raw Gaussian readouts (not
arbitrary new versions) to the same white interpolation fluctuations. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.R007.BlockApprox

theorem raw_readout_ae {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}(J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    (m:ℕ)(v:ℝ):⇑(J (rawPhysical m v))=ᵐ[P]
    fun w=>sqrt v*J (physicalLoad (log ((m:ℝ)+1)) (log v)) w:=by
  rw [rawPhysical,map_smul]
  exact Lp.coeFn_smul _ _

theorem physical_seam_evaluation {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}(J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    {k m:ℕ}(kp:0<k)(km:k≤m)(B:ℝ→Ω→ℝ)
    (modi:∀s:ℝ,⇑(J ((k/2:ℝ) • defectLoad k kp ((k:ℝ)+s)))=ᵐ[P] B s)
    {u:ℝ}(ui:u∈Icc (k:ℝ) ((k:ℝ)+1)):
    let Y:=fun v (z:Ω)=>sqrt v*J (physicalLoad (log ((m:ℝ)+1)) (log v)) z
    ∀ᵐz ∂P,Y u z-(((k:ℝ)+1-u)*Y k z+(u-k)*Y ((k:ℝ)+1) z)=(sqrt 2/k)*B (u-k) z:=by
  intro Y
  let a:=(k:ℝ)+1-u;let b:=u-k
  have E:=congrArg J (raw_single_cell_identity kp km ui)
  simp only [map_sub,map_add,map_smul] at E
  let r:=fun v=>J (rawPhysical m v)
  let d:=J (defectLoad k kp u)
  change r u-(a • r k + b • r ((k:ℝ)+1))=(1/sqrt 2) • d at E
  have H:=modi (u-k)
  rw [show (k:ℝ)+(u-k)=u by ring,map_smul] at H
  have K:(k:ℝ)≠0:=by exact_mod_cast kp.ne'
  filter_upwards [Lp.coeFn_sub (r u) (a • r k+b • r ((k:ℝ)+1)),
    Lp.coeFn_add (a • r k) (b • r ((k:ℝ)+1)),Lp.coeFn_smul a (r k),
    Lp.coeFn_smul b (r ((k:ℝ)+1)),Lp.coeFn_smul (1/sqrt 2) d,
    Lp.coeFn_smul ((k:ℝ)/2) d,H,raw_readout_ae J m u,
    raw_readout_ae J m k,raw_readout_ae J m ((k:ℝ)+1)] with z s t c e i g h v j l
  have Z:=congrArg (fun x:Lp ℝ 2 P=>x z) E
  change (r u-(a • r k+b • r ((k:ℝ)+1))) z=((1/sqrt 2) • d:Lp ℝ 2 P) z at Z
  rw [s,Pi.sub_apply,t,Pi.add_apply,c,e,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,i,Pi.smul_apply,smul_eq_mul] at Z
  change (r u) z=Y u z at v
  change (r k) z=Y k z at j
  change (r ((k:ℝ)+1)) z=Y ((k:ℝ)+1) z at l
  rw [v,j,l] at Z
  change Y u z-(a*Y k z+b*Y ((k:ℝ)+1) z)=(sqrt 2/k)*B (u-k) z
  rw [Z,←h,g,Pi.smul_apply,smul_eq_mul]
  rw [←mul_assoc]
  have coeff:(sqrt 2/(k:ℝ))*((k:ℝ)/2)=1/sqrt 2:=by
    field_simp [K,(sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne']
    nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2)]
  rw [coeff]

#print axioms physical_seam_evaluation
end KiwiLean.R007.Gaussian
