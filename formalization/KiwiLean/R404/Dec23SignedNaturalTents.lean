import KiwiLean.R404.Dec23SignedFullReads
import KiwiLean.R404.Dec23LeadingFromContinuousTents
/-! Genuine ordinary area-tent intensity at any signed natural parameter.
It is read from the entire original cluster; an infinite cluster has zero
test value, including at a positive limiting parameter. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory Function ArmMenger PhysicalArm Pivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology
def signedAreaTent {v:ℝ}(vp:0<v):VolumeRead where
  test:=fun x=>volumeTent ((x-1)/v)
  continuous:=volumeTent_cont.comp ((continuous_id.sub continuous_const).div_const v)
  unit:=fun _=>⟨volumeTent_nonneg _,volumeTent_le_one _⟩
  off:=fun _ h=>volumeTent_zero (Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) vp.le))

theorem signed_natural_tent_means {c lam:ℝ}(hc:0<c)(disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (paper:CriticalPaperLimits centerDisk)(tags:SignedReferenceCorrelations lam):
    ∀h:ℕ,0<h→Nonempty (OrdinaryTentMean lam h):=by
  intro h hp
  let v:=positiveTentWidth h
  have vp:0<v:=by dsimp only [v,positiveTentWidth];positivity
  let F:=signedAreaTent vp
  have support (x:ℝ)(hx:1+2*v≤x):F.test x=0:=by
    apply volumeTent_zero (Or.inr _)
    exact (le_div_iff₀ vp).mpr (by linarith only [hx])
  obtain ⟨A,H⟩:=F.signed_all_mesh_intensities (1+2*v) support hc disk paper tags
  refine ⟨⟨A,?_⟩⟩
  intro m p grow ang
  let R (i:ℕ):ℝ:=(m i:ℝ)^(1/volumeExponent)
  have byGeom:0<1/volumeExponent:=by norm_num [volumeExponent]
  have inf:Tendsto R atTop atTop:=(tendsto_rpow_atTop byGeom).comp (tendsto_natCast_atTop_atTop.comp grow)
  have scale₁ (n:ℕ): ((n:ℝ)^(1/volumeExponent))^(3/4:ℝ)=(n:ℝ)^(36/91:ℝ):=by
    rw [←Real.rpow_mul (Nat.cast_nonneg n)];congr 1;norm_num [volumeExponent]
  have scale₂ (n:ℕ): ((n:ℝ)^(1/volumeExponent))^armExponent=(n:ℝ)^(5/91:ℝ):=by
    rw [←Real.rpow_mul (Nat.cast_nonneg n)];congr 1;norm_num [volumeExponent,armExponent]
  have rescale (n:ℕ): ((n:ℝ)^(1/volumeExponent))^volumeExponent=(n:ℝ):=by
    rw [←Real.rpow_mul (Nat.cast_nonneg n),div_mul_cancel₀ _ (by norm_num [volumeExponent]:volumeExponent≠0),Real.rpow_one]
  have clock:Tendsto (fun n=>((p n:ℝ)-(critical:ℝ))*(R n)^(3/4:ℝ)) atTop (𝓝 lam):=by
    refine ang.congr fun n=>?_
    change ((p n:ℝ)-1/2)*(m n:ℝ)^(36/91:ℝ)=_
    exact congrArg (((p n:ℝ)-1/2)*·) (scale₁ _).symm
  refine (H inf p clock).congr fun n=>?_
  dsimp only [VolumeRead.full, F,signedAreaTent,finiteVolumeValue,R,v,areaTemplate]
  rw [scale₂,rescale]

#print axioms signed_natural_tent_means
end KiwiLean.R404.Triangular.RecordCross
