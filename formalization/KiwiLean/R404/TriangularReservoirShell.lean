import KiwiLean.R404.TriangularReservoirGeometry
import Mathlib.Data.Set.Card.Arithmetic

/-! R404: on a finite dyadic shell, visible bits in B_(2r) suffice for
the shell test, attachment of each fixed reservoir and the visible
mass. The hidden mass terms are actual separately measurable functions
of the strict interiors. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular.ReservoirGeometry

variable {ι : Type*} (G : ReservoirGeometry ι)

def visibleBox (b : ℕ) : Set Site :=
  G.exterior ∩ {x | siteRadius x ≤ b}

theorem finite_visibleBox (b : ℕ) : (G.visibleBox b).Finite := by
  refine (finite_latticeBox (b : ℝ)).subset ?_
  intro x hx
  change (siteRadius x : ℝ) ≤ b
  exact_mod_cast hx.2

def localSites (b : ℕ) (ω : Config) : Set Site :=
  G.exteriorSites ω ∩ {x | siteRadius x ≤ b}

def localExteriorCluster (b : ℕ) (ω : Config) : Set Site :=
  {x | Walk (G.localSites b ω) 0 x}

def LocalAttached (b : ℕ) (ω : Config) (i : ι) : Prop :=
  ∃ x ∈ G.boundary i, x ∈ G.localExteriorCluster b ω

theorem EqOn.localSites_eq {b : ℕ} {ω ω' : Config}
    (h : Set.EqOn ω ω' (G.visibleBox b)) :
    G.localSites b ω = G.localSites b ω' := by
  ext x
  change (ω x = true ∧ x ∈ G.exterior) ∧ siteRadius x ≤ b ↔
    (ω' x = true ∧ x ∈ G.exterior) ∧ siteRadius x ≤ b
  constructor
  · intro hx
    exact ⟨⟨(h ⟨hx.1.2,hx.2⟩).symm.trans hx.1.1,hx.1.2⟩,hx.2⟩
  · intro hx
    exact ⟨⟨(h ⟨hx.1.2,hx.2⟩).trans hx.1.1,hx.1.2⟩,hx.2⟩

theorem localExteriorCluster_eq_of_agrees {b : ℕ} {ω ω' : Config}
    (h : Set.EqOn ω ω' (G.visibleBox b)) :
    G.localExteriorCluster b ω = G.localExteriorCluster b ω' := by
  unfold localExteriorCluster
  rw [EqOn.localSites_eq G h]

theorem hitsLayer_iff_of_agrees {b l : ℕ} {ω ω' : Config}
    (h : Set.EqOn ω ω' (G.visibleBox b)) (hle : l ≤ b) :
    HitsLayer (G.exteriorSites ω) l ↔ HitsLayer (G.exteriorSites ω') l := by
  have h' : Set.EqOn ω ω' (G.visibleBox l) :=
    fun _ hx => h ⟨hx.1,hx.2.trans hle⟩
  change (∃ x, siteRadius x = l ∧ Walk (G.localSites l ω) 0 x) ↔
    (∃ x, siteRadius x = l ∧ Walk (G.localSites l ω') 0 x)
  rw [EqOn.localSites_eq G h']

theorem boundariesOpen_of_agrees {b : ℕ} {ω ω' : Config}
    (h : Set.EqOn ω ω' (G.visibleBox b))
    (hB : ∀ i ⦃x⦄, x ∈ G.boundary i → siteRadius x ≤ b)
    (ho : G.BoundariesOpen ω) : G.BoundariesOpen ω' := by
  intro i x hx
  exact (h ⟨G.boundary_subset_exterior i hx,hB i hx⟩).symm.trans (ho i hx)

theorem radialShell_iff_visibleTests {r : ℕ} (hr : 0 < r) {ω : Config}
    (ho : G.BoundariesOpen ω)
    (h₁ : ∀ x, siteRadius x = r → x ∈ G.exterior)
    (h₂ : ∀ x, siteRadius x = 2*r → x ∈ G.exterior) :
    ω ∈ radialShell clusterRadius (r : ℝ) ↔
      HitsLayer (G.exteriorSites ω) r ∧ ¬ HitsLayer (G.exteriorSites ω) (2*r) := by
  have hc : ENNReal.ofReal (2*(r : ℝ)) = ((2*r : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  change ENNReal.ofReal (r : ℝ) ≤ clusterRadius ω ∧ clusterRadius ω < ENNReal.ofReal (2*(r : ℝ)) ↔ _
  rw [ENNReal.ofReal_natCast, hc, lt_iff_not_ge, G.le_clusterRadius_iff_exterior_layer ho hr h₁,
    G.le_clusterRadius_iff_exterior_layer ho (by omega : 0 < 2*r) h₂]

theorem shell_iff_of_agrees {r : ℕ} (hr : 0 < r) {ω ω' : Config}
    (h : Set.EqOn ω ω' (G.visibleBox (2*r)))
    (ho : G.BoundariesOpen ω) (ho' : G.BoundariesOpen ω')
    (h₁ : ∀ x, siteRadius x = r → x ∈ G.exterior)
    (h₂ : ∀ x, siteRadius x = 2*r → x ∈ G.exterior) :
    ω ∈ radialShell clusterRadius (r : ℝ) ↔ ω' ∈ radialShell clusterRadius (r : ℝ) := by
  rw [G.radialShell_iff_visibleTests hr ho h₁ h₂, G.radialShell_iff_visibleTests hr ho' h₁ h₂,
    G.hitsLayer_iff_of_agrees h (by omega : r ≤ 2*r), G.hitsLayer_iff_of_agrees h le_rfl]

/-- There are no invisible extra vertices reachable by excursions
outside B_(2r) on this shell. Every prefix of any open witness walk
belongs to the origin cluster and hence is inside the box. -/
theorem exteriorCluster_eq_local_on_shell {r : ℕ} {ω : Config}
    (h : ω ∈ radialShell clusterRadius (r : ℝ)) :
    G.exteriorCluster ω = G.localExteriorCluster (2*r) ω := by
  ext x
  constructor
  · intro hx
    have hu := originCluster_subset_box_of_radius_le (r := 2*(r : ℝ))
      (by positivity) (show clusterRadius ω ≤ ENNReal.ofReal (2*(r : ℝ)) from h.2.le)
    show Walk (G.localSites (2*r) ω) 0 x
    refine Walk.restrict_of_component hx ?_
    intro z hz
    have hz' : z ∈ originCluster ω :=
      mem_originCluster_iff_walk.mpr (hz.mono
        (show G.exteriorSites ω ⊆ openSites ω from inter_subset_left))
    have hh := hu hz'
    change (siteRadius z : ℝ) ≤ 2*(r : ℝ) at hh
    change siteRadius z ≤ 2*r
    exact_mod_cast hh
  · intro hx
    exact (show Walk (G.localSites (2*r) ω) 0 x from hx).mono inter_subset_left

def wiredMass (i : ι) (bits : G.interior i → Bool) : ℕ :=
  (G.wiredCluster i bits).ncard

theorem measurable_wiredMass {i : ι} (h : (G.interior i).Finite) :
    Measurable (G.wiredMass i) := by
  let _ : Finite (G.interior i) := h.to_subtype
  exact measurable_of_countable _

/-- Exact, non-probabilistic exterior-record volume identity. The
visible mass and the set of indices in the sum depend only on visible
bits in B_(2r); each term depends on one hidden region. -/
theorem volume_add_on_shell [Fintype ι] {r : ℕ} {ω : Config}
    (ho : G.BoundariesOpen ω) (h : ω ∈ radialShell clusterRadius (r : ℝ)) :
    (clusterVolume ω).toNat = (G.localExteriorCluster (2*r) ω).ncard +
      ∑ i : ι, if G.LocalAttached (2*r) ω i then G.wiredMass i (G.restrictBits ω i) else 0 := by
  have hloc := G.exteriorCluster_eq_local_on_shell h
  let W i := if G.Attached ω i then G.wiredCluster i (G.restrictBits ω i) else ∅
  have hset : originCluster ω = G.exteriorCluster ω ∪ ⋃ i, W i :=
    G.originCluster_eq_glued ho
  have hW (i) : W i ⊆ G.interior i := by
    intro x hx
    change x ∈ (if _ then _ else _) at hx
    split_ifs at hx with ha
    · exact hx.1
    · exact (Set.notMem_empty _ hx).elim
  have hf : (originCluster ω).Finite := by
    apply Set.encard_ne_top_iff.mp
    apply (finite_radius_iff_finite_volume ω).mp
    exact ne_top_of_lt (h.2.trans_le le_top)
  have he : (G.exteriorCluster ω).Finite := hf.subset (by rw [hset]; exact subset_union_left)
  have hfw (i) : (W i).Finite := hf.subset (by
    rw [hset]
    exact (subset_iUnion W i).trans subset_union_right)
  have hp : Pairwise (fun i j => Disjoint (W i) (W j)) :=
    fun i j hij => (G.disjoint hij).mono (hW i) (hW j)
  have hdis : Disjoint (G.exteriorCluster ω) (⋃ i, W i) := by
    apply Set.disjoint_left.mpr
    intro x hxe hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (Walk.target_mem hxe).2 i (hW i hi)
  have hut : (⋃ i, W i).Finite := finite_iUnion hfw
  change (originCluster ω).ncard = _
  rw [hset, Set.ncard_union_eq hdis he hut, Set.ncard_iUnion_of_finite hfw hp, finsum_eq_sum_of_fintype, hloc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have ha : G.Attached ω i ↔ G.LocalAttached (2*r) ω i := by
    unfold Attached LocalAttached
    rw [hloc]
  simp only [W, ha]
  split_ifs <;> simp [wiredMass]

#print axioms radialShell_iff_visibleTests
#print axioms measurable_wiredMass
#print axioms volume_add_on_shell

end KiwiLean.R404.Triangular.ReservoirGeometry
