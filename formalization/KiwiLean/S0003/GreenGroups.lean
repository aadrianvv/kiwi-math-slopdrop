import KiwiLean.S0003.ComparisonSmall
import KiwiLean.S0003.ScaledGroups
import KiwiLean.S0003.GreenTarget

/-! From separated Green comparisons and killed-flow data to the
relative vacancy test on each fixed layer. No uniformity in the
cardinality of the layer or in the chosen offset family is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Set Filter Real MeasureTheory Arrangement Polar Rayleigh
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω] {d : ℕ}
    {E : ι → Experiment α Ω} {P : ι → Measure Ω}
    {A : ι → α → Set Ω} {D : ι → α → Chart d}
    {T : Finset (Label d) → ι → α → Finset α}
    {c ζ V g κ J a x : ℝ} {r : ι → ℝ} {l : Filter ι}

def GroupTargets (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (E : ι → Experiment α Ω) (P : ι → Measure Ω) (A : ι → α → Set Ω)
    (D : ι → α → Chart d) (T : Finset (Label d) → ι → α → Finset α)
    (c ζ V g κ J a x : ℝ) (r : ι → ℝ) (l : Filter ι) :=
  ∀ k : ℕ, 0 < k → ∀ S, ∃ C H B : ℝ, 0 ≤ H ∧
    ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k,
      ∃ v : s → Coord d → α, (∀ j : s, T S i j = (testOffsets c S).image (v j)) ∧
      ∀ Y : s → Finset (Coord d), (∀ j, Y j ⊆ testOffsets c S) →
        Nonempty (Target F (scaledCaps s (D i) Y (level d a (r i) x) ζ κ (r i))
          (d-2) V g C H J (r i) (V*level d a (r i) x/(κ*r i^(d-2))) (B*√(r i^(d-2)))
          ((P i).real (joint (A i) (Mesh.additions s v Y))))

theorem green_groups (hd : 3 ≤ d) (zp : 0 ≤ ζ) (vp : 0 < V) (gp : 0 < g) (kp : 0 < κ)
    (hj : 1 < J * ((d-2 : ℕ) : ℝ)) (hr : Tendsto r l (𝓝[>] 0))
    [∀ i, IsProbabilityMeasure (P i)]
    {K : Set (Chart d)} (hc : IsCompact K)
    (charts : ∀ᶠ i in l, ∀ j ∈ (E i).grid.sites, D i j ∈ K)
    (targets : GroupTargets F E P A D T c ζ V g κ J a x r l) :
    GroupEstimate E P A D T c ζ (fun i => level d a (r i) x) l := by
  intro k S ε he
  by_cases hk : k = 0
  · subst k
    refine Eventually.of_forall fun i s hs => ?_
    rw [Mesh.layer_zero,Finset.mem_singleton] at hs
    subst s
    obtain ⟨v,q⟩ := empty_offsets c ζ (level d a (r i) x) S (A i) (D i) (P i) ε he
    exact ⟨v,fun j => False.elim (Finset.notMem_empty _ j.property),q⟩
  obtain ⟨C,H,B,hp,record⟩ := targets k (Nat.pos_of_ne_zero hk) S
  obtain ⟨R,br,b⟩ := charts_bounded hc (cluster (testOffsets c S)) ζ
  have hb : 0 < d-2 := by omega
  have dp : 0 < d := by omega
  let U := (k:ℝ) * (2 * κ)
  have ht := duration_large hr hb dp vp kp a x
  have large : Tendsto (fun i => level d a (r i) x) l atTop :=
    tendsto_atTop_add_const_right l x (center_large dp hr a)
  obtain ⟨hRate,hp₀,hδ⟩ := match_scales hr hb dp hj H U V g B κ a x
  have B₀ := relative_budget_limit gp ht hRate hp₀ hδ V C
  filter_upwards [record,charts,hr.eventually self_mem_nhdsWithin,
    comparison_small hr hb hj H U V g,ht.eventually (eventually_ge_atTop 1),
    hRate.eventually (gt_mem_nhds (show 0 < g/2 by positivity)),
    B₀.eventually (gt_mem_nhds he),large.eventually (eventually_ge_atTop 1),
    large.eventually (eventually_ge_atTop (4*R)),
    large.eventually (eventually_ge_atTop (|clusterError d R| + betaRate d * R))]
    with i hi chart rp small time rate bound one grow big
  intro s hs
  obtain ⟨⟨sub,card⟩,_⟩ := (E i).grid.layer_mem.mp hs
  let inst : Nonempty s := Finset.nonempty_coe_sort.mpr
    (Finset.card_pos.mp (by omega))
  obtain ⟨v,hv,q⟩ := hi s hs
  refine ⟨v,hv,fun Y hY => ?_⟩
  obtain ⟨f⟩ := q Y hY
  have pos : 0 < r i := rp
  have size := scaled_bound s (D i) Y hd kp pos one grow zp br big (fun j y hy =>
    b _ (chart _ (sub j.property)) _ (Finset.insert_subset_insert 0 (hY j) hy))
  rw [card] at size
  have R₀ := (f.matching pos small.1 hp kp (zero_lt_one.trans_le one)
    size small.2.1 small.2.2).relative time rate.le
  rw [scaled_cost s (D i) Y kp pos] at R₀
  exact R₀.trans bound.le

#print axioms green_groups
end KiwiLean.S0003.Green
