import KiwiLean.R404.Dec23TrueGridOccupation
import KiwiLean.R404.Dec23VolumeRadius

/-! Exact bridge from the actual conditional-law-free rooted-site test
to an ordinary unlabelled finite-cluster area occupation. Infinite clusters
and vacant sites contribute zero individually, at every p. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory Metric TopologicalSpace
open scoped ENNReal NNReal Topology Classical BigOperators

def actualComponentArea (R:ℝ)(center:Site)(n t m u v:ℕ)(C:Set Site):ℝ≥0:=
  if finite:C.Finite then if present:C.Nonempty then
    gridComponentArea R center n t m u v finite.toFinset
      (by obtain ⟨x,hx⟩:=present;exact ⟨x,finite.mem_toFinset.mpr hx⟩)
    else 0 else 0

theorem site_count_from_component_area {R:ℝ}(rp:0<R)(center:Site){n:ℕ}(np:0<n)(t m u v:ℕ)(C:Set Site):
    (∑z∈reservoirCore center t,if z∈C then trimmedComponent u v m (3*t) C z else 0)=
      (n:ℝ)*(actualComponentArea R center n t m u v C:ℝ):=by
  by_cases finite:C.Finite
  · by_cases present:C.Nonempty
    · have h:finite.toFinset.Nonempty:=by obtain ⟨x,hx⟩:=present;exact ⟨x,finite.mem_toFinset.mpr hx⟩
      simpa only [actualComponentArea,dif_pos finite,dif_pos present,finite.mem_toFinset,finite.coe_toFinset] using
        finite_component_true_grid_area rp center np t m u v finite.toFinset h
    · have E:C=∅:=Set.not_nonempty_iff_eq_empty.mp present
      subst C
      simp [actualComponentArea]
  · have card:C.encard=⊤:=Set.Infinite.encard_eq finite
    simp [actualComponentArea,dif_neg finite,trimmedComponent,card]

/-- At the exact integer-to-radius conversion, the coefficient in front of
the measured ensemble occupation is R²/#cell. Its limit at fixed spatial
aperture is the reciprocal continuum cell area, not an arbitrary scalar. -/
theorem real_trimmed_area_identity (ω:Config)(center:Site) {n:ℕ}(np:0<n)(t m u v:ℕ)
    (low:n≤u) (hi:v≤2*n):
    let R:=volumeRadius n
    let A:=reservoirCore center t
    cellAverage ((n:ℝ)^(5/91:ℝ)) A (trimmedMacroMass n m t u v) ω =
      R^2/(A.card:ℝ)*∑C∈A.image (spatialCluster ω),(actualComponentArea R center n t m u v C:ℝ):=by
  intro R A
  have E:R^2=(n:ℝ)^(5/91:ℝ)*(n:ℝ):=by
    change ((n:ℝ)^(1/volumeExponent))^2=_
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _),←Real.rpow_add_one (Nat.cast_pos.mpr np).ne']
    norm_num [volumeExponent]
  rw [cellAverage,trimmed_site_count _ _ _ _ _ _ _ low hi]
  simp_rw [site_count_from_component_area (volumeRadius_pos np) center np]
  rw [←Finset.mul_sum,E]
  ring

#print axioms site_count_from_component_area
#print axioms real_trimmed_area_identity
end KiwiLean.R404.Triangular.RecordCross
end
