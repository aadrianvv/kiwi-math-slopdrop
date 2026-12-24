module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerTangentCut
public import Mathlib.Analysis.Convex.Topology

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Set Filter
open scoped Topology BigOperators
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V]

omit [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] in
theorem tangent_ray_shrink {S : Set V} (hS : Convex ℝ S) {p v : V}
    (hp : p∈S) {t : ℝ} (ht : 0<t) (hv : p+t•v ∈ S)
    {r : ℝ} (hr : 0≤r) (hrt : r≤t) : p+r•v∈S := by
  have H := hS.add_smul_sub_mem hp hv (t:=r/t)
    ⟨div_nonneg hr ht.le,(div_le_iff₀ ht).mpr (by simpa using hrt)⟩
  have J : p+t•v-p = t•v := by abel
  rwa [J,smul_smul,div_mul_cancel₀ _ ht.ne'] at H

/-- On a closed convex set, radial membership near the origin from the
right is the indicator of the (one-sided, non-closed-definition) tangent. -/
theorem tangent_indicator_eventually (S : Set V) (hc : IsClosed S)
    (hS : Convex ℝ S) (p v : V) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, indicator S (p+t•v)=indicator (tangentAt S p) v := by
  classical
  by_cases hv : v∈tangentAt S p
  · obtain ⟨hp,t,ht,hvT⟩ := hv
    have evP : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r := self_mem_nhdsWithin
    have evL : ∀ᶠ r : ℝ in 𝓝[>] 0, r<t :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)
    filter_upwards [evP,evL] with r hr hrt
    have H := tangent_ray_shrink hS hp ht hvT hr.le hrt.le
    simp [indicator,H,show v∈tangentAt S p from ⟨hp,t,ht,hvT⟩]
  · by_cases hp : p∈S
    · have evP : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r := self_mem_nhdsWithin
      filter_upwards [evP] with r hr
      have H : p+r•v∉S := fun J=>hv ⟨hp,r,hr,J⟩
      simp [indicator,H,hv]
    · have H : Continuous (fun t : ℝ=>p+t•v) := by fun_prop
      have he : ∀ᶠ r : ℝ in 𝓝[>] 0, p+r•v∈Sᶜ := by
        apply mem_nhdsWithin_of_mem_nhds
        exact H.continuousAt.eventually_mem (hc.isOpen_compl.mem_nhds (by simpa using hp))
      filter_upwards [he] with r hr
      simp [indicator,hv,show p+r•v∉S from hr]

/-- Every finite rational relation between indicators of closed convex
sets remains true on their radial tangents at each point. -/
theorem tangent_indicator_finite_relation {I : Type*} [Fintype I]
    (S : Set V) (T : I→Set V) (a : I→ℚ)
    (hS : Convex ℝ S) (cS : IsClosed S)
    (hT : ∀ i, Convex ℝ (T i)) (cT : ∀ i, IsClosed (T i))
    (h : ∀ x, indicator S x=∑ i,a i*indicator (T i) x) (p v : V) :
    indicator (tangentAt S p) v=∑ i,a i*indicator (tangentAt (T i) p) v := by
  have eS := tangent_indicator_eventually S cS hS p v
  have eT : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, indicator (T i) (p+t•v)=indicator (tangentAt (T i) p) v := by
    exact Filter.eventually_all.mpr fun i=>tangent_indicator_eventually (T i) (cT i) (hT i) p v
  have H : ∀ᶠ _ : ℝ in 𝓝[>] 0,
    indicator (tangentAt S p) v=∑ i,a i*indicator (tangentAt (T i) p) v := by
    filter_upwards [eS,eT] with t hs ht
    simpa only [hs,ht] using h (p+t•v)
  exact H.exists.choose_spec

#print axioms tangent_indicator_finite_relation
end KiwiLean.Speyer.Structure.Penultimate
