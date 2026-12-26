import KiwiLean.S0003.AngularLaw
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Rotational invariance of the angular law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped Pointwise

variable {d : ℕ} (R : Space d ≃ₗᵢ[ℝ] Space d)

def spin (θ : Direction d) : Direction d :=
  ⟨R θ.val,by simp⟩

lemma continuous_spin : Continuous (spin R) :=
  (R.continuous.comp continuous_subtype_val).subtype_mk _

lemma spin_cone (s : Set (Direction d)) :
    Ioo (0:ℝ) 1 • (Subtype.val '' (spin R ⁻¹' s)) =
      R ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨t,ht,_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨t,ht,_,⟨spin R v,hv,rfl⟩,(map_smul R t v.val).symm⟩
  rintro ⟨t,ht,_,⟨v,hv,rfl⟩,h⟩
  refine ⟨t,ht,_,⟨spin R.symm v,?_,rfl⟩,?_⟩
  · change spin R (spin R.symm v) ∈ s
    rwa [show spin R (spin R.symm v) = v by ext; simp [spin]]
  apply R.injective
  change t • v.val = R x at h
  simpa only [spin,map_smul,LinearIsometryEquiv.apply_symm_apply] using h

theorem uniform_spin : MeasurePreserving (spin R) (uniform d) (uniform d) := by
  have H := (continuous_spin R).measurable
  refine ⟨H,?_⟩
  ext s hs
  rw [Measure.map_apply H hs,uniform,Measure.smul_apply,Measure.smul_apply]
  congr 1
  unfold area
  rw [Measure.toSphere_apply' _ (H hs),Measure.toSphere_apply' _ hs,spin_cone]
  congr 1
  exact R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding _

def power (d : ℕ) := (2-(d:ℝ))/2

def kernel (a : ℝ) (x y : Space d) := (‖x-y‖^2 + a) ^ power d

def shell (a : ℝ) (x : Space d) :=
  ∫ θ : Direction d, kernel a x θ.val ∂uniform d

lemma kernel_cont {a : ℝ} (ap : 0 < a) :
    Continuous (fun z : Space d × Space d => kernel a z.1 z.2) := by
  exact (((continuous_fst.sub continuous_snd).norm.pow 2).add continuous_const).rpow_const
    (fun z => Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) ap).ne')

lemma shell_spin {a : ℝ} (ap : 0 < a) (x : Space d) :
    shell a (R x) = shell a x := by
  have L := uniform_spin R
  have C : Continuous (fun θ : Direction d => kernel a (R x) θ.val) :=
    (kernel_cont (d := d) ap).comp (f := fun θ : Direction d => (R x,θ.val)) (continuous_const.prodMk continuous_subtype_val)
  unfold shell
  conv_lhs => rw [← L.map_eq,integral_map L.measurable.aemeasurable C.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  change kernel a (R x) (R θ.val) = kernel a x θ.val
  unfold kernel
  rw [← map_sub,R.norm_map]

lemma radial {a : ℝ} (ap : 0 < a) {x y : Space d} (e : ‖x‖ = ‖y‖) :
    shell a x = shell a y := by
  conv_rhs => rw [← Submodule.reflection_sub e]
  exact (shell_spin _ ap _).symm

end Newton
end KiwiLean.S0003
