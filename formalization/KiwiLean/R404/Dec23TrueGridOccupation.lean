import KiwiLean.R404.Dec23TrimmedClusterArea
import KiwiLean.R404.Dec23AreaScaleChange

/-! Identification of the actual hard Euclidean-chart occupation with its
cell lattice statistic, including independent mass cutoffs, half-open
radial endpoints, and the factor n converting per-site 1/n area back to
cardinality. This is pathwise for every finite occupied component. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory Metric TopologicalSpace
open scoped ENNReal NNReal Topology Classical BigOperators

def actualGridWindow (R:ℝ)(center:Site)(t m:ℕ)(S:NonemptyCompacts (ℝ×ℝ)):Set (ℝ×ℝ):=
  {y|dist (areaPoint R center) y≤((t/20:ℕ):ℝ)/R ∧
     ((3*t:ℕ):ℝ)/R≤UnmarkedArea.viewRadius S y ∧ UnmarkedArea.viewRadius S y<(m:ℝ)/R}

theorem measurable_actualGridWindow (R:ℝ) (center:Site) (t m:ℕ)(S:NonemptyCompacts (ℝ×ℝ)):
    MeasurableSet (actualGridWindow R center t m S):=by
  have rad:Continuous (UnmarkedArea.viewRadius S):=continuous_const.dist NonemptyCompacts.isometry_singleton.continuous
  exact (isClosed_le (continuous_const.dist continuous_id) continuous_const).measurableSet.inter
    ((isClosed_le continuous_const rad).measurableSet.inter (isOpen_lt rad continuous_const).measurableSet)

/-- The band is selected from the actual total mass of the component's
unlabelled counting measure. -/
def gridComponentArea (R:ℝ)(center:Site)(n t m u v:ℕ)(C:Finset Site)(hc:C.Nonempty):ℝ≥0:=
  let a:ℝ≥0:=(n:ℝ≥0)⁻¹
  let μ:=areaClusterMeasure R a C
  if (u:ℝ≥0)*a≤μ.mass ∧ μ.mass<(v:ℝ≥0)*a then
    μ (actualGridWindow R center t m (areaFiniteSupport R C hc)) else 0

theorem finite_component_true_grid_area {R:ℝ} (rp:0<R)(center:Site){n:ℕ}(np:0<n)(t m u v:ℕ)
    (C:Finset Site)(hc:C.Nonempty):
    (∑z∈reservoirCore center t,if z∈C then trimmedComponent u v m (3*t) (C:Set Site) z else 0)=
       (n:ℝ)*(gridComponentArea R center n t m u v C hc:ℝ):=by
  let A:=reservoirCore center t
  let W:=trimmedComponent u v m (3*t) (C:Set Site)
  let S:=actualGridWindow R center t m (areaFiniteSupport R C hc)
  let a:ℝ≥0:=(n:ℝ≥0)⁻¹
  have nn:0<(n:ℝ):=Nat.cast_pos.mpr np
  have ar:0<a:=inv_pos.mpr (by exact_mod_cast np)
  have sw:(∑z∈A,if z∈C then W z else 0)=∑z∈C,if z∈A then W z else 0:=by
    rw [←Finset.sum_filter,←Finset.sum_filter]
    congr 1
    ext z
    simp [and_comm]
  change (∑z∈A,if z∈C then W z else 0)=_
  rw [sw]
  have cond: ((u:ℝ≥0)*a≤(areaClusterMeasure R a C).mass ∧ (areaClusterMeasure R a C).mass<(v:ℝ≥0)*a) ↔
      (u≤C.card ∧ C.card<v):=by
    rw [areaClusterMeasure_mass,mul_comm a,mul_le_mul_iff_left₀ ar,mul_lt_mul_iff_left₀ ar]
    exact_mod_cast Iff.rfl
  change _=(n:ℝ)*((if (u:ℝ≥0)*a≤(areaClusterMeasure R a C).mass ∧ (areaClusterMeasure R a C).mass<(v:ℝ≥0)*a then (areaClusterMeasure R a C) S else 0:ℝ≥0):ℝ)
  rw [if_congr cond (fun _=>rfl) (fun _=>rfl)]
  have comp (z:Site): W z=
      if u≤C.card ∧ C.card<v ∧ UnmarkedArea.viewRadius (areaFiniteSupport R C hc) (areaPoint R z)<(m:ℝ)/R ∧
        ((3*t:ℕ):ℝ)/R≤UnmarkedArea.viewRadius (areaFiniteSupport R C hc) (areaPoint R z) then 1 else 0:=by
    simpa only [div_le_div_iff_of_pos_right nn,div_lt_div_iff_of_pos_right nn,Nat.cast_le,Nat.cast_lt] using trimmed_component_area_core rp C hc np u v m (3*t) z
  by_cases mass:u≤C.card ∧ C.card<v
  · rw [if_pos mass,areaClusterMeasure_set _ _ _ _ (measurable_actualGridWindow ..)]
    push_cast
    have bill:(n:ℝ)*(a:ℝ)=1:=by change (n:ℝ)*(n:ℝ)⁻¹=1;rw [mul_inv_cancel₀ nn.ne']
    rw [←mul_assoc,bill,one_mul]
    apply Finset.sum_congr rfl
    intro z _
    rw [comp]
    have cell:(z∈A) ↔ dist (areaPoint R center) (areaPoint R z)≤((t/20:ℕ):ℝ)/R:=areaPoint_cell rp center z t
    by_cases inCell:z∈A <;> simp [S,actualGridWindow,←cell,inCell,mass.1,mass.2,and_comm]
  · rw [if_neg mass,NNReal.coe_zero,mul_zero]
    apply Finset.sum_eq_zero
    intro z _
    rw [comp,if_neg (fun H=>mass ⟨H.1,H.2.1⟩)]
    simp

#print axioms finite_component_true_grid_area
end KiwiLean.R404.Triangular.RecordCross
end
