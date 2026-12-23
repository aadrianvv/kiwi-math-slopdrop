import KiwiLean.R404.Dec23PeriodicClipping
import KiwiLean.R404.TriangularSpatialRounding
/-! Remove a continuum of fixed nonzero bias parameters from the ordinary
multi-point input: it suffices to know its two signed unit snapshots.
This is an exact equality on the ORIGINAL lattice, floors included; even the
clipped finite Bernoulli parameter is unchanged when the scale is relabelled. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Filter Real MeasureTheory Function
open scoped ENNReal Classical Topology

def signedBias (θ R:ℝ):Icc (0:ℝ) 1:=
  ⟨max 0 (min 1 (1/2+θ*R^(-(3/4:ℝ)))),le_max_left ..,max_le zero_le_one (min_le_left _ _)⟩

def rescaledTagLaw {ι:Type*}(z:ι)(v:ι→ℝ×ℝ)(h θ R:ℝ):ℝ:=
  let u:=fun j=>latticeFloorSite R (v j)
  R^h*(siteLaw (signedBias θ R)).real (planeRoot (u z) u)

theorem lattice_floor_cancels {s:ℝ}(sp:0<s)(R:ℝ)(v:ℝ×ℝ):
    latticeFloorSite (R/s) (s • v)=latticeFloorSite R v:=by
  simp only [latticeFloorSite,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,←mul_assoc,div_mul_cancel₀ _ sp.ne']

theorem signed_cancellation {s R θ σ:ℝ}(sp:0<s)(Rp:0<R)(amp:σ*s^(3/4:ℝ)=θ):
    signedBias σ (R/s)=signedBias θ R:=by
  have E:σ*(R/s)^(-(3/4:ℝ))=θ*R^(-(3/4:ℝ)):=by
    rw [Real.div_rpow Rp.le sp.le,Real.rpow_neg sp.le,div_inv_eq_mul,←amp]
    ring
  exact Subtype.ext (congrArg (fun y:ℝ=>max 0 (min 1 (1/2+y))) E)

theorem signed_snapshot_rescaling {ι:Type*}(z:ι)(v:ι→ℝ×ℝ)(h:ℝ){s R θ σ:ℝ}
    (sp:0<s)(Rp:0<R)(amp:σ*s^(3/4:ℝ)=θ):
    rescaledTagLaw z v h θ R=s^h*rescaledTagLaw z (fun i=>s • v i) h σ (R/s):=by
  simp only [rescaledTagLaw,lattice_floor_cancels sp,signed_cancellation sp Rp amp,Real.div_rpow Rp.le sp.le]
  field_simp [(Real.rpow_pos_of_pos sp h).ne']

theorem nonzero_from_two_unit_snapshots {ι:Type*}(z:ι)(h:ℝ)
    (unitLaw:∀v:ι→ℝ×ℝ,Injective v→∀σ:ℝ,σ=1 ∨ σ= -1→∃a:ℝ,Tendsto (rescaledTagLaw z v h σ) atTop (𝓝 a))
    (v:ι→ℝ×ℝ)(inj:Injective v){θ:ℝ}(ne:θ≠0):∃a:ℝ,Tendsto (rescaledTagLaw z v h θ) atTop (𝓝 a):=by
  let s:=|θ|^(4/3:ℝ)
  let σ:ℝ:=if 0<θ then 1 else -1
  have sp:0<s:=Real.rpow_pos_of_pos (abs_pos.mpr ne) _
  have s34:s^(3/4:ℝ)=|θ|:=by dsimp only [s]; rw [←Real.rpow_mul (abs_nonneg θ),show (4/3:ℝ)*(3/4)=1 by norm_num,Real.rpow_one]
  have sign:σ=1 ∨ σ= -1:=by by_cases pos:0<θ <;> simp [σ,pos]
  have amplitude:σ*s^(3/4:ℝ)=θ:=by
    rw [s34]
    by_cases pos:0<θ
    · simp [σ,pos,abs_of_pos pos]
    · simp [σ,pos,abs_of_nonpos (le_of_not_gt pos)]
  let w:=fun i=>s • v i
  have wi:Injective w:=by
    intro i j eq
    apply inj
    have same:=congrArg (fun x:ℝ×ℝ=>s⁻¹ • x) eq
    simpa only [w,smul_smul,inv_mul_cancel₀ sp.ne',one_smul] using same
  obtain ⟨a,law⟩:=unitLaw w wi σ sign
  have inf:Tendsto (fun R:ℝ=>R/s) atTop atTop:=by simpa only [div_eq_mul_inv,id_eq] using tendsto_id.atTop_mul_const (inv_pos.mpr sp)
  refine ⟨s^h*a,((law.comp inf).const_mul (s^h)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R Rp
  exact (signed_snapshot_rescaling z v h sp Rp amplitude).symm

#print axioms signed_snapshot_rescaling
#print axioms nonzero_from_two_unit_snapshots
end KiwiLean.R404.Triangular.PeriodicPlateau
