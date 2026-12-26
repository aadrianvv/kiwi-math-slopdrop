import KiwiLean.R405.RationalSphereCharts
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.Group.Neighborhood

/-! # The original rational sphere map is continuous, open and analytic at every input
Prove this in the true one-point compactification, including both appearances
of infinity. No metric model of the sphere, global uniformization, algebraic
measure of critical values, or extra hypothesis that the rational map is open.
-/
namespace KiwiLean.R405
open Set Filter Function Metric Bornology Topology Complex Polynomial
open scoped OnePoint Polynomial
noncomputable section

/-- Spherical inversion, defined correctly also at 0 and ∞. -/
def coordinateInversion (z:OnePoint ℂ) : OnePoint ℂ := z.elim (↑(0:ℂ)) inverseParameter

theorem coordinateInversion_involutive : Involutive coordinateInversion := by
  intro z
  cases z using OnePoint.rec with
  | infty => simp [coordinateInversion,inverseParameter]
  | coe x =>
    by_cases h:x=0
    · simp [coordinateInversion,inverseParameter,h]
    · simp [coordinateInversion,inverseParameter,h,inv_ne_zero h]

theorem continuous_inverseParameter : Continuous inverseParameter := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx:x=0
  · subst x
    rw [continuousAt_iff_punctured_nhds,show inverseParameter 0=∞ from by simp [inverseParameter]]
    have h : Tendsto (fun z:ℂ => ((z⁻¹:ℂ):OnePoint ℂ)) (𝓝[≠] (0:ℂ)) (𝓝 ∞) := by
      have hh := OnePoint.tendsto_coe_infty (X:=ℂ)
      rw [coclosedCompact_eq_cocompact,←Metric.cobounded_eq_cocompact] at hh
      exact hh.comp tendsto_inv₀_nhdsNE_zero
    have hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), z≠0 := self_mem_nhdsWithin
    exact h.congr' (hn.mono fun z hz => by
      simp [inverseParameter,show z≠0 from hz])
  · apply ContinuousAt.congr ((OnePoint.continuous_coe.continuousAt (x:=x⁻¹)).comp (continuousAt_inv₀ hx))
    filter_upwards [continuousAt_id.eventually_ne hx] with z hz
    change z≠0 at hz
    simp [inverseParameter,hz]

theorem continuous_coordinateInversion : Continuous coordinateInversion := by
  apply (OnePoint.continuous_iff _).mpr
  refine ⟨?_,continuous_inverseParameter⟩
  change Tendsto inverseParameter (coclosedCompact ℂ) (𝓝 ((0:ℂ):OnePoint ℂ))
  rw [coclosedCompact_eq_cocompact,←Metric.cobounded_eq_cocompact]
  exact ((OnePoint.continuous_coe.continuousAt.tendsto.comp tendsto_inv₀_cobounded) :
    Tendsto (fun z:ℂ => ((z⁻¹:ℂ):OnePoint ℂ)) _ _).congr'
    ((eventually_ne_cobounded (0:ℂ)).mono fun z hz => by simp [inverseParameter,hz])

def sphereInvert : OnePoint ℂ≃ₜOnePoint ℂ where
  toEquiv := ⟨coordinateInversion,coordinateInversion,coordinateInversion_involutive,coordinateInversion_involutive⟩
  continuous_toFun := continuous_coordinateInversion
  continuous_invFun := continuous_coordinateInversion

theorem inverseParameter_openEmbedding : Topology.IsOpenEmbedding inverseParameter :=
  sphereInvert.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

/-- Nonconstant spherical germs in genuine coordinate readings map a full
source-neighborhood filter to the full spherical-neighborhood filter. -/
theorem sphere_germ_map {F:ℂ→OnePoint ℂ} (ha:SphericalAnalyticLift F)
    (hn:¬∀ᶠ z in 𝓝 (0:ℂ),F z=F 0) : Filter.map F (𝓝 0)=𝓝 (F 0) := by
  obtain ⟨u,hu,huv|huv⟩:=ha
  · have nc:¬∀ᶠ z in 𝓝 (0:ℂ),u z=u 0 := by
      intro c
      exact hn ((huv.and c).mono fun _ e => e.1.trans ((congrArg (fun z:ℂ=>(z:OnePoint ℂ)) e.2).trans huv.self_of_nhds.symm))
    have full := le_antisymm hu.continuousAt.tendsto (hu.eventually_constant_or_nhds_le_map_nhds.resolve_left nc)
    change Filter.map F (𝓝 0)=_
    rw [Filter.map_congr huv,show (fun z:ℂ => (u z:OnePoint ℂ))=((↑):ℂ→OnePoint ℂ) ∘ u from rfl,
      ←Filter.map_map,full,OnePoint.isOpenEmbedding_coe.map_nhds_eq,huv.self_of_nhds]
  · have nc:¬∀ᶠ z in 𝓝 (0:ℂ),u z=u 0 := by
      intro c
      exact hn ((huv.and c).mono fun _ e => e.1.trans ((congrArg inverseParameter e.2).trans huv.self_of_nhds.symm))
    have full := le_antisymm hu.continuousAt.tendsto (hu.eventually_constant_or_nhds_le_map_nhds.resolve_left nc)
    rw [Filter.map_congr huv,←Filter.map_map,full,inverseParameter_openEmbedding.map_nhds_eq,huv.self_of_nhds]
    rfl

/-- A genuine local source about every sphere point, normalized to 0; no pole
or neighborhood of infinity is discarded. -/
def sphereSource (z:OnePoint ℂ) (t:ℂ) : OnePoint ℂ :=
  z.elim (inverseParameter t) (fun u => ((t+u:ℂ):OnePoint ℂ))

theorem sphereSource_zero (z:OnePoint ℂ) : sphereSource z 0=z := by
  cases z using OnePoint.rec <;> simp [sphereSource,inverseParameter]

theorem sphereSource_injective (z:OnePoint ℂ) : Injective (sphereSource z) := by
  cases z using OnePoint.rec with
  | infty => exact inverseParameter_openEmbedding.injective
  | coe u => exact OnePoint.coe_injective.comp (add_left_injective u)

theorem sphereSource_map (z:OnePoint ℂ) : Filter.map (sphereSource z) (𝓝 0)=𝓝 z := by
  cases z using OnePoint.rec with
  | infty => exact (inverseParameter_openEmbedding.map_nhds_eq 0).trans (congrArg nhds (sphereSource_zero ∞))
  | coe u =>
    change Filter.map (((↑):ℂ→OnePoint ℂ) ∘ (·+u)) (𝓝 (0:ℂ))=_
    rw [←Filter.map_map,map_add_right_nhds,zero_add,OnePoint.isOpenEmbedding_coe.map_nhds_eq]

theorem sphereSource_hol (z:OnePoint ℂ) : SphericalAnalyticLift (sphereSource z) := by
  cases z using OnePoint.rec with
  | infty => exact ⟨id,analyticAt_id,Or.inr .rfl⟩
  | coe u => exact ⟨(·+u),by fun_prop,Or.inl .rfl⟩

/-- Full, honest ambient neighborhoods for every iterate of the original
projectively presented rational map. A finite fiber cannot contain a whole
disk, including when the basepoint is a critical point mapped to a pole. -/
theorem original_rational_neighborhoods (n:ℕ) (P Q:ℂ[X]) (hP:P.natDegree≤n) (hQ:Q.natDegree≤n)
    (hno:∀ z:ℂ,P.eval z≠0 ∨ Q.eval z≠0) (htop:P.coeff n≠0 ∨ Q.coeff n≠0)
    (hnQ:Q≠0) (hnP:∀ c:ℂ,P≠Polynomial.C c*Q) (j:ℕ) :
    Continuous ((sphereRational n P Q)^[j]) ∧ IsOpenMap ((sphereRational n P Q)^[j]) := by
  let f:=sphereRational n P Q
  have H (z:OnePoint ℂ) : SphericalAnalyticLift (f^[j] ∘ sphereSource z) := by
    induction j with
    | zero => exact sphereSource_hol z
    | succ k ih =>
      have T:=rational_on_spherical_lift n P Q hP hQ hno htop ih
      simpa only [Function.iterate_succ',Function.comp_assoc] using T
  have A (z:OnePoint ℂ) : Filter.map (f^[j]) (𝓝 z)=𝓝 (f^[j] z) := by
    let G:=f^[j] ∘ sphereSource z
    have fin := (sphere_rational_finite_iters n P Q hnQ hnP j (f^[j] z)).preimage (sphereSource_injective z).injOn
    have nc:¬∀ᶠ t in 𝓝 (0:ℂ),G t=G 0 := by
      intro it
      have fixed : ((sphereSource z) ⁻¹' ((f^[j]) ⁻¹' {f^[j] z}))∈𝓝 (0:ℂ) := by
        filter_upwards [it] with t ht
        change G t=f^[j] z
        simpa [G,sphereSource_zero] using ht
      exact infinite_of_mem_nhds (0:ℂ) fixed fin
    have E:=sphere_germ_map (H z) nc
    rw [←Filter.map_map,sphereSource_map,Function.comp_apply,sphereSource_zero] at E
    exact E
  exact ⟨continuous_iff_continuousAt.mpr (fun z => (A z).le),isOpenMap_iff_nhds_le.mpr fun z => (A z).ge⟩

#print axioms sphere_germ_map
#print axioms original_rational_neighborhoods
end
end KiwiLean.R405
