import KiwiLean.S0003.KilledAffineForm
import KiwiLean.S0003.GroundFromParallelogram
/-! An actual minimizer on the killed domain, at unit ambient L² mass,
provides precisely the repository's weak ground state on its honest affine
enlargement. No full-vs-killed form equality, generator, or heat law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.AffineKilledData
open Set killedAffineSpace
open scoped RealInnerProductSpace
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {K:Submodule ℝ H} {one:H}

theorem bottom_of_normalized_minimum (D:AffineKilledData K one) (u:K) (unit:‖u‖=1)
    (least:∀v:K,‖v‖=1→D.E u≤D.E v):
    Rayleigh.bottom D.form (traceSpace K one)=D.E u:=by
  rw [D.genuine_affine_bottom]
  let S:Set ℝ:={y|∃v:K,0<‖v‖^2 ∧ D.E v/‖v‖^2=y}
  have mem:D.E u∈S:=⟨u,by rw [unit];norm_num,by rw [unit];norm_num⟩
  apply le_antisymm (csInf_le (show BddBelow S from ⟨0,fun _ ⟨v,p,e⟩=>e ▸ div_nonneg (D.nn v) p.le⟩) mem)
  apply le_csInf ⟨_,mem⟩
  rintro _ ⟨v,p,rfl⟩
  have pos:0<‖v‖:=by
    by_contra! h
    have e:‖v‖=0:=le_antisymm h (norm_nonneg v)
    rw [e] at p
    norm_num at p
  let c:ℝ:=‖v‖⁻¹
  have nrm:‖c • v‖=1:=by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_cancel₀ pos.ne']
  have m:=least (c • v) nrm
  rw [D.scale] at m
  simpa only [c,inv_pow,inv_mul_eq_div] using m

def ground_of_true_killed_minimum (D:AffineKilledData K one) (u:K) (unit:‖u‖=1)
    (least:∀v:K,‖v‖=1→D.E u≤D.E v)
    (par:∀v w:K,D.E (v+w)+D.E (v-w)=2*D.E v+2*D.E w):
    Rayleigh.Ground D.form (traceSpace K one):=by
  let r:=Real.sqrt D.mass
  let φ:=r • includeKilled one u
  have r2:r^2=D.mass:=Real.sq_sqrt D.mp.le
  have hp:φ∈traceSpace K one:=K.smul_mem r u.property
  have us:‖includeKilled one u‖=1:=unit
  have mass:‖φ‖^2=D.form.V:=by
    change ‖r • includeKilled one u‖^2=D.mass
    rw [norm_smul,Real.norm_eq_abs,us,mul_one,sq_abs,r2]
  have first:D.form.energy φ=Rayleigh.bottom D.form (traceSpace K one)*D.form.V:=by
    rw [D.bottom_of_normalized_minimum u unit least]
    change D.form.energy (r • includeKilled one u)=D.E u*D.mass
    rw [D.form.hom,r2,D.form_killed,mul_comm]
  apply Rayleigh.ground_of_parallelogram_minimum D.form _ φ hp mass first _ D.form_inner_mean
  intro f g
  change D.E (residueLinear D.apart (f+g))+D.E (residueLinear D.apart (f-g))=_
  rw [map_add,map_sub]
  exact par _ _

#print axioms bottom_of_normalized_minimum
#print axioms ground_of_true_killed_minimum
end KiwiLean.S0003.AffineKilledData
