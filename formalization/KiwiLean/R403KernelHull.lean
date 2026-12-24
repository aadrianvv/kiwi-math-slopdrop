import KiwiLean.R403BumpEnergy
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# R403: compact hull of the continuous physical kernel

Instead of taking a hull of point sets and then proving continuity of the
bump projection, take the hull of its integral kernel in the compact-open
topology. Boundedness and uniform continuity give compactness directly by
Arzelà–Ascoli. Angular translations act continuously on the resulting hull.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal Real
noncomputable section
namespace KiwiLean.R403.Transfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def unscale (y : E) := (2 * π)⁻¹ • y

lemma unscale_scale (x : E) : unscale (scale x) = x :=
  inv_smul_smul₀ (by positivity) x

lemma scale_unscale (x : E) : scale (unscale x) = x :=
  smul_inv_smul₀ (by positivity) x

namespace Hull

variable (q : C(E × E, ℂ))

def translate (y : E) : C(E × E, ℂ) :=
  ⟨fun z ↦ q (z.1 + unscale y,z.2 + unscale y), by fun_prop⟩

lemma translate_add (y z : E) :
    translate (translate q z) y = translate q (y + z) := by
  ext p
  simp only [translate, unscale, ContinuousMap.coe_mk, smul_add, add_assoc]

lemma translate_zero : translate q 0 = q := by
  ext p
  simp [translate, unscale]

def space := closure (range (translate q))

lemma nonempty : (space q).Nonempty := ⟨translate q 0, subset_closure (mem_range_self 0)⟩

variable [FiniteDimensional ℝ E]

lemma continuous_translate : Continuous (fun p : E × C(E × E, ℂ) ↦ translate p.2 p.1) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (E × C(E × E, ℂ)) × (E × E) ↦
    z.1.2 (z.2.1 + unscale z.1.1,z.2.2 + unscale z.1.1))
  apply Continuous.eval
  · fun_prop
  · unfold unscale; fun_prop

lemma invariant (y : E) : MapsTo (fun p ↦ translate p y) (space q) (space q) := by
  have hc : Continuous (fun p : C(E × E, ℂ) ↦ translate p y) :=
    continuous_translate.comp (continuous_const.prodMk continuous_id)
  apply MapsTo.closure _ hc
  rintro _ ⟨z, rfl⟩
  exact ⟨y+z, (translate_add q y z).symm⟩

omit [FiniteDimensional ℝ E] in
lemma compact {C : ℝ} (hu : UniformContinuous q) (hb : ∀ z, ‖q z‖ ≤ C) :
    IsCompact (space q) := by
  let S := range (translate q)
  let F := fun p : C(E × E, ℂ) ↦ (p : E × E → ℂ)
  have he : UniformEquicontinuous (F ∘ ((↑) : S → C(E × E, ℂ))) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hu ε hε
    refine ⟨δ, hδ, fun x y hxy p ↦ ?_⟩
    obtain ⟨z, hz⟩ := p.property
    change dist (p.val x) (p.val y) < ε
    rw [← hz]
    apply h
    simpa only [Prod.dist_eq, dist_add_right] using hxy
  let 𝔖 := {K : Set (E × E) | IsCompact K}
  have h𝔖 : ⋃₀ 𝔖 = univ :=
    eq_univ_iff_forall.mpr fun x ↦ mem_sUnion_of_mem (mem_singleton x) isCompact_singleton
  have : T0Space (UniformOnFun (E × E) ℂ 𝔖) :=
    t0Space_of_injective_of_continuous (UniformOnFun.toFun 𝔖).injective
      (UniformOnFun.uniformContinuous_toFun h𝔖).continuous
  apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := F)
    (𝔖 := 𝔖) (fun _ h ↦ h)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    (fun K _ ↦ he.equicontinuous.equicontinuousOn K)
  intro K _ x _
  refine ⟨Metric.closedBall (0 : ℂ) C, isCompact_closedBall _ _, ?_⟩
  rintro _ ⟨z, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hb _

lemma approx (p : space q) :
    ∃ ys : ℕ → E, ∀ z, Tendsto (fun n ↦ translate q (ys n) z) atTop (𝓝 (p.val z)) := by
  obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.mp p.property
  choose ys hys using hx
  refine ⟨ys, fun z ↦ ?_⟩
  simp_rw [hys]
  exact (continuous_id.eval (continuous_const (y := z))).continuousAt.tendsto.comp ht

def flow (y : E) : C(space q, space q) where
  toFun p := ⟨translate p.val y, invariant q y p.property⟩
  continuous_toFun := (continuous_translate.comp
    (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

lemma continuous_flow : Continuous (fun z : E × space q ↦ flow q z.1 z.2) :=
  (continuous_translate.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

lemma flow_add (y z : E) (p : space q) :
    flow q y (flow q z p) = flow q (y+z) p := Subtype.ext (translate_add _ _ _)

lemma flow_zero (p : space q) : flow q 0 p = p := Subtype.ext (translate_zero _)

lemma commute (y z : E) : Function.Commute (flow q y) (flow q z) := by
  intro p
  rw [flow_add, flow_add, add_comm]

#print axioms compact
#print axioms approx
#print axioms continuous_flow

end Hull
end KiwiLean.R403.Transfer
