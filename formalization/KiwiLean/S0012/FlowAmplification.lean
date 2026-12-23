import KiwiLean.S0012.ChoiceFlow
import KiwiLean.S0012.ConeBorel
import KiwiLean.S0012.SomeDescendant
import KiwiLean.S0012.PrefixDimension
import KiwiLean.S0012.DimensionLocal
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! A positive annealed probability of positive-mass rays with the local
cylinder estimate amplifies to an almost-sure lower bound for every
full-mass Borel set. The good-tree event is Borel for the actual flow. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

theorem measurable_boundary_prefix (n : ℕ) : Measurable (fun x : BoundaryRay => rayPrefix x.seq n) := by
  apply measurable_to_countable'; intro v
  by_cases h : v.length=n
  · have e : (fun x : BoundaryRay => rayPrefix x.seq n) ⁻¹' ({v}:Set Address) = addressCone v := by
      ext x; change rayPrefix x.seq n=v ↔ rayPrefix x.seq v.length=v; rw [h]
    rw [e]; exact measurable_addressCone _
  · have e : (fun x : BoundaryRay => rayPrefix x.seq n) ⁻¹' ({v}:Set Address)=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr; intro x hx
      change rayPrefix x.seq n=v at hx; exact h (by rw [←hx,prefix_length])
    rw [e]; exact MeasurableSet.empty

variable (M : Tree→Measure BoundaryRay)
  (hM : ∀ v, Measurable (fun T => M T (addressCone v)))

include hM in
theorem measurable_pair_mass (n : ℕ) : Measurable (fun p : Tree×BoundaryRay => M p.1 (rayCylinder p.2 n)) := by
  have H := measurable_from_prod_countable_left (f:=fun p : Tree×Address => M p.1 (addressCone p.2)) hM
  simpa only [Function.comp_def,prefix_at_ray] using H.comp (measurable_fst.prodMk ((measurable_boundary_prefix n).comp measurable_snd))

def goodPairs (s : ℝ) : Set (Tree×BoundaryRay) := {p | ∃ N : ℕ, ∀ n≥N, M p.1 (rayCylinder p.2 n) ≤ ENNReal.ofReal (Real.exp (-s*(n:ℝ)))}

include hM in
theorem measurable_goodPairs (s : ℝ) : MeasurableSet (goodPairs M s) := by
  unfold goodPairs; simp only [ofPred_exists,ofPred_forall]
  exact MeasurableSet.iUnion fun N=> MeasurableSet.iInter fun n=>MeasurableSet.iInter fun _=> measurableSet_le (measurable_pair_mass M hM n) measurable_const

variable [∀ T,IsProbabilityMeasure (M T)]

include hM in
theorem measurable_goodTree (s : ℝ) : MeasurableSet {T : Tree | 0<M T (Prod.mk T ⁻¹' goodPairs M s)} := by
  let κ : Kernel Tree BoundaryRay := ⟨M,Measure.measurable_of_measurable_coe M (fun _ h=>measurable_flow_of_cones M hM h)⟩
  exact measurableSet_lt measurable_const (Kernel.measurable_kernel_prodMk_left_of_finite (κ:=κ) (measurable_goodPairs M hM s) (fun T=>inferInstanceAs (IsFiniteMeasure (M T))))

include hM in
theorem ae_full_mass_lower_of_positive_routes (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν : ∀ᵐ k ∂ν,2≤k)
    (s : ℝ≥0) (hs : 0<s) (hgood : 0<gw ν {T : Tree | 0<M T (Prod.mk T ⁻¹' goodPairs M s)})
    (hpos : ∀ᵐ T ∂gw ν,∀ v,Legal T v → M T (addressCone v) ≠ 0)
    (hcon : ∀ T v B,MeasurableSet B → M T (B∩addressCone v) = M T (addressCone v)*M (below T v) (prependRay v ⁻¹' B)) :
    ∀ᵐ T ∂gw ν, ∀ B, MeasurableSet B → M T Bᶜ=0 → (s:ℝ≥0∞)≤dimH B := by
  have hx := ae_legal_some_descendant ν hν (measurable_goodTree M hM s) hgood
  filter_upwards [hpos,hx] with T ht h
  obtain ⟨v,hv,hg⟩:=h
  apply full_mass_lower_from_descendant (M T) (M (below T v)) v (M T (addressCone v)) (ht v hv) (hcon T v)
  apply eventual_mass_dim_lower (M (below T v)) s hs (Prod.mk (below T v) ⁻¹' goodPairs M s) hg
  intro x hx
  exact eventually_atTop.mpr hx

#print axioms measurable_goodTree
#print axioms ae_full_mass_lower_of_positive_routes
end
end KiwiLean.S0012
