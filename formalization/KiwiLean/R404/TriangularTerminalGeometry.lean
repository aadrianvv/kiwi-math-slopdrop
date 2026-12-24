import KiwiLean.R404.TriangularReservoirRecords
import KiwiLean.R404.TriangularReservoirArmMoments

/-! R404: terminal-shell exterior geometry. Finite masks cannot change
whether the visible cluster is finite; reaching the tested visible
layer is already decidable from visible sites. This is the path
interface for grouping infinite exterior observations into countably
many actual records. -/

noncomputable section

open Set MeasureTheory Filter Function
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

namespace ReservoirGeometry

variable {ι : Type*} (G : ReservoirGeometry ι)

theorem exteriorSites_eq_of_agrees {ω ω' : Config} (h : Set.EqOn ω ω' G.exterior) :
    G.exteriorSites ω = G.exteriorSites ω' := by
  ext x
  change (ω x = true ∧ x ∈ G.exterior) ↔ (ω' x = true ∧ x ∈ G.exterior)
  exact ⟨fun hx => ⟨(h hx.2).symm.trans hx.1,hx.2⟩,fun hx => ⟨(h hx.2).trans hx.1,hx.2⟩⟩

theorem exteriorCluster_eq_of_agrees {ω ω' : Config} (h : Set.EqOn ω ω' G.exterior) :
    G.exteriorCluster ω = G.exteriorCluster ω' := by
  unfold exteriorCluster
  rw [G.exteriorSites_eq_of_agrees h]

theorem finite_originCluster_iff_exterior [Finite ι] {ω : Config} (ho : G.BoundariesOpen ω)
    (hfin : ∀ i, (G.interior i).Finite) :
    (originCluster ω).Finite ↔ (G.exteriorCluster ω).Finite := by
  rw [G.originCluster_eq_glued ho]
  constructor
  · intro h
    exact h.subset subset_union_left
  · intro h
    refine h.union (finite_iUnion fun i => ?_)
    split_ifs
    · exact (hfin i).subset fun _ h => h.1
    · exact finite_empty

theorem terminalShell_iff_exterior [Finite ι] {r : ℕ} (hr : 0 < r)
    {ω : Config} (ho : G.BoundariesOpen ω) (hfin : ∀ i, (G.interior i).Finite)
    (hvis : ∀ x, siteRadius x = r → x ∈ G.exterior) :
    ω ∈ terminalShell clusterRadius (r : ℝ) ↔
      HitsLayer (G.exteriorSites ω) r ∧ (G.exteriorCluster ω).Finite := by
  change ENNReal.ofReal (r : ℝ) ≤ clusterRadius ω ∧ clusterRadius ω ≠ ⊤ ↔ _
  rw [ENNReal.ofReal_natCast,G.le_clusterRadius_iff_exterior_layer ho hr hvis,
    finite_radius_iff_finite_volume]
  change _ ∧ (originCluster ω).encard ≠ ⊤ ↔ _
  rw [Set.encard_ne_top_iff,G.finite_originCluster_iff_exterior ho hfin]

theorem terminalShell_iff_agrees [Finite ι] {r : ℕ} (hr : 0 < r) {ω ω' : Config}
    (ho : G.BoundariesOpen ω) (ho' : G.BoundariesOpen ω')
    (hfin : ∀ i, (G.interior i).Finite) (hvis : ∀ x, siteRadius x = r → x ∈ G.exterior)
    (h : Set.EqOn ω ω' G.exterior) :
    ω ∈ terminalShell clusterRadius (r : ℝ) ↔ ω' ∈ terminalShell clusterRadius (r : ℝ) := by
  rw [G.terminalShell_iff_exterior hr ho hfin hvis,G.terminalShell_iff_exterior hr ho' hfin hvis,
    G.exteriorSites_eq_of_agrees h,G.exteriorCluster_eq_of_agrees h]

/-- The volume formula on any finite cluster, with no B_(2r)
truncation of the exterior at the terminal shell. -/
theorem volume_add_of_finite [Fintype ι] {ω : Config}
    (ho : G.BoundariesOpen ω) (h : (originCluster ω).Finite) :
    (clusterVolume ω).toNat = (G.exteriorCluster ω).ncard +
      ∑ i : ι, if G.Attached ω i then G.wiredMass i (G.restrictBits ω i) else 0 := by
  let W i := if G.Attached ω i then G.wiredCluster i (G.restrictBits ω i) else ∅
  have hset : originCluster ω = G.exteriorCluster ω ∪ ⋃ i, W i :=
    G.originCluster_eq_glued ho
  have hW (i) : W i ⊆ G.interior i := by
    intro x hx
    change x ∈ (if _ then _ else _) at hx
    split_ifs at hx with ha
    · exact hx.1
    · exact (Set.notMem_empty _ hx).elim
  have he : (G.exteriorCluster ω).Finite := h.subset (by rw [hset]; exact subset_union_left)
  have hfw (i) : (W i).Finite := h.subset (by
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
  rw [hset, Set.ncard_union_eq hdis he hut, Set.ncard_iUnion_of_finite hfw hp, finsum_eq_sum_of_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold W
  split_ifs <;> simp [wiredMass]

theorem measurableSet_mem_exteriorCluster (x : Site) :
    MeasurableSet {ω | x ∈ G.exteriorCluster ω} := by
  refine measurableSet_walk (fun z => ?_) 0 x
  by_cases hz : z ∈ G.exterior
  · simpa only [exteriorSites,mem_inter_iff,hz,and_true,openSites,mem_ofPred_eq] using
      (show MeasurableSet {ω : Config | ω z = true} from
        (measurableSet_singleton true).preimage (measurable_pi_apply z))
  · simp [exteriorSites,hz]

theorem measurable_exteriorMass_nat : Measurable (fun ω => (G.exteriorCluster ω).ncard) :=
  (measurable_of_countable ENat.toNat).comp (measurable_encard_family G.measurableSet_mem_exteriorCluster)

theorem measurableSet_attached (i : ι) : MeasurableSet {ω | G.Attached ω i} := by
  have he : {ω | G.Attached ω i} = ⋃ x : G.boundary i, {ω | x.val ∈ G.exteriorCluster ω} := by
    ext ω
    simp only [Attached,mem_ofPred_eq,mem_iUnion]
    exact ⟨fun ⟨x,hx,hwy⟩ => ⟨⟨x,hx⟩,hwy⟩,fun ⟨x,h⟩ => ⟨x.val,x.property,h⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun x => G.measurableSet_mem_exteriorCluster x.val

end ReservoirGeometry

namespace ReservoirExploration

variable {r : ℕ} {M : Type*} (X : ReservoirExploration r M)

/-- Stable selection fibers are finite visible cylinders even without
imposing a shell event. -/
theorem measurableSet_select_fiber (m : M) : MeasurableSet {ω | X.select ω = m} := by
  let T := {b : (X.layout m).visibleBox (2*r) → Bool // X.select (X.complete ⟨m,b⟩) = m}
  let _ : Finite ((X.layout m).visibleBox (2*r)) := ((X.layout m).finite_visibleBox (2*r)).to_subtype
  have he : {ω | X.select ω = m} =
      ⋃ b : T, {ω | X.localRead ⟨m,b.val⟩ ω = b.val} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · intro h
      let q : X.Code := ⟨m,fun x => ω x.val⟩
      have hh := X.localRead_eq_iff_agrees.mp (show X.localRead q ω = q.2 from rfl)
      have hh' : Set.EqOn ω (X.complete q) ((X.layout (X.select ω)).visibleBox (2*r)) := by
        rw [h]
        exact hh
      exact ⟨⟨q.2,(X.stable _ _ hh').trans h⟩,rfl⟩
    · rintro ⟨b,hb⟩
      let q : X.Code := ⟨m,b.val⟩
      have hh := X.localRead_eq_iff_agrees.mp hb
      have hh' : Set.EqOn (X.complete q) ω
          ((X.layout (X.select (X.complete q))).visibleBox (2*r)) := by
        rw [b.property]
        exact fun _ hx => (hh hx).symm
      exact (X.stable _ _ hh').trans b.property
  rw [he]
  exact MeasurableSet.iUnion fun b =>
    (measurableSet_singleton _).preimage (X.measurable_localRead ⟨m,b.val⟩)

end ReservoirExploration

#print axioms ReservoirGeometry.terminalShell_iff_agrees
#print axioms ReservoirGeometry.volume_add_of_finite
#print axioms ReservoirExploration.measurableSet_select_fiber

end KiwiLean.R404.Triangular
