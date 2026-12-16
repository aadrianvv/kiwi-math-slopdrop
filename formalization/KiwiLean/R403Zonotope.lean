import KiwiLean.R403EdgeErosion
import KiwiLean.R403Halfspaces

/-! # The finite planar peeling argument

A nontrivial compact intersection of finitely many closed halfplanes
has an edge: the top points of a continuum of parallel slices cannot
all lie on finitely many singleton faces. After removing the segment
parallel to a full edge we still have an intersection of halfplanes
with the very same normals. No singleton face can become an edge,
and the selected edge disappears. Induct on the number of constraints
whose faces are not subsingletons.
-/

set_option autoImplicit false

open Set Module Filter Topology
open scoped Pointwise Classical

noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- A zonotope in the literal Minkowski-sum convention. -/
def IsZonotope (K : Set E) : Prop :=
  ∃ (n : ℕ) (p q : Fin n → E), K = ∑ i, segment ℝ (p i) (q i)

variable {ι : Type*} [Fintype ι]

private def edges (K : Set E) (g : ι → E →L[ℝ] ℝ) (b : ι → ℝ) :=
  Finset.univ.filter fun i => ¬{x | x ∈ K ∧ g i x = b i}.Subsingleton

private theorem mem_edges {g : ι → E →L[ℝ] ℝ} {b : ι → ℝ} {i : ι} :
    i ∈ edges K g b ↔ ¬{x | x ∈ K ∧ g i x = b i}.Subsingleton := by
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem touched_at_max {g : ι → E →L[ℝ] ℝ} {b : ι → ℝ}
    (hrep : ∀ x, x ∈ K ↔ ∀ i, g i x ≤ b i)
    {z w : E} (hz : z ∈ K) {l h : E →L[ℝ] ℝ} (hl : l w = 0) (hh : 0 < h w)
    (hmax : ∀ y ∈ K, l y = l z → h y ≤ h z) :
    ∃ i, g i z = b i := by
  by_contra! hne
  have ht : Tendsto (fun u : ℝ => z + u • w) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous (fun u : ℝ => z + u • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i, g i (z + u • w) < b i := by
    apply eventually_all.mpr
    intro i
    exact (((g i).continuous.tendsto z).comp ht).eventually
      (gt_mem_nhds (lt_of_le_of_ne ((hrep z).mp hz i) (hne i)))
  obtain ⟨u, hu, hu'⟩ := (he.and (self_mem_nhdsWithin : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioi 0)).exists
  have hz' := (hrep (z + u • w)).mpr (fun i => (hu i).le)
  have he' := hmax _ hz' (by rw [map_add, map_smul, hl, smul_zero, add_zero])
  rw [map_add, map_smul, smul_eq_mul] at he'
  exact (not_lt.mpr he') (lt_add_of_pos_right _ (mul_pos hu' hh))

variable [FiniteDimensional ℝ E]

private theorem exists_edge (hd : finrank ℝ E = 2) (hK : IsCompact K)
    (hc : Convex ℝ K) (hn : ¬K.Subsingleton)
    {g : ι → E →L[ℝ] ℝ} {b : ι → ℝ}
    (hrep : ∀ x, x ∈ K ↔ ∀ i, g i x ≤ b i) :
    ∃ i, i ∈ edges K g b := by
  by_contra! hne
  let F : ι → Set E := fun i => {x | x ∈ K ∧ g i x = b i}
  have hfin : (⋃ i, F i).Finite := Set.finite_iUnion fun i =>
    (not_not.mp (mt mem_edges.mpr (hne i))).finite
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hn
  obtain ⟨l, hl⟩ := exists_positive_form (sub_ne_zero.mpr hxy.symm)
  rw [map_sub] at hl
  obtain ⟨w, hw, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := l.toLinearMap)
      (by rw [hd, Module.finrank_self]; norm_num))
  obtain ⟨h, hh⟩ := exists_positive_form hne
  refine Set.Icc_infinite (sub_pos.mp hl) ((hfin.image l).subset ?_)
  intro t ht
  have him : Convex ℝ (l '' K) := hc.linear_image l.toLinearMap
  obtain ⟨u, hu, hut⟩ := him.ordConnected.out (mem_image_of_mem l hx) (mem_image_of_mem l hy) ht
  have hslice : IsCompact {z | z ∈ K ∧ l z = t} :=
    hK.inter_right (isClosed_eq l.continuous continuous_const)
  obtain ⟨z, ⟨hz, hzt⟩, hmax⟩ := hslice.exists_isMaxOn ⟨u, hu, hut⟩ h.continuous.continuousOn
  obtain ⟨i, hi⟩ := touched_at_max (l := l) hrep hz hw hh
    (fun y hy hyz => hmax ⟨hy, hyz.trans hzt⟩)
  exact ⟨z, mem_iUnion.mpr ⟨i, hz, hi⟩, hzt⟩

omit [FiniteDimensional ℝ E] in
private theorem tightened_edges (g : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (v : E) :
    edges (edgeErosion K v) g (fun i => min (b i) (b i - g i v)) ⊆ edges K g b := by
  intro i hi
  rw [mem_edges] at hi ⊢
  intro hs
  apply hi
  intro x hx y hy
  rcases min_choice (b i) (b i - g i v) with h | h
  · exact hs ⟨hx.1.1, hx.2.trans h⟩ ⟨hy.1.1, hy.2.trans h⟩
  have hx' : g i (x+v) = b i := by rw [map_add, hx.2.trans h, sub_add_cancel]
  have hy' : g i (y+v) = b i := by rw [map_add, hy.2.trans h, sub_add_cancel]
  exact add_right_cancel (hs ⟨hx.1.2, hx'⟩ ⟨hy.1.2, hy'⟩)

private theorem peel (hd : finrank ℝ E = 2)
    (g : ι → E →L[ℝ] ℝ) (b : ι → ℝ)
    (hK : IsCompact K) (hc : Convex ℝ K) (hs : CentrallySymmetric K) (hne : K.Nonempty)
    (hrep : ∀ x, x ∈ K ↔ ∀ i, g i x ≤ b i)
    (hzero : ∀ i, g i = 0 → 0 < b i) (n : ℕ) (hn : (edges K g b).card ≤ n) :
    ∃ (m : ℕ) (c : E) (v : Fin m → E), m ≤ n ∧ (∀ i, v i ≠ 0) ∧
      K = {c} + ∑ i, segment ℝ (0:E) (v i) := by
  induction n using Nat.strong_induction_on generalizing K b with
  | h n ih =>
    by_cases h : K.Subsingleton
    · obtain ⟨c, hcm⟩ := hne
      refine ⟨0, c, Fin.elim0, Nat.zero_le _, fun i => i.elim0, ?_⟩
      simpa using h.eq_singleton_of_mem hcm
    obtain ⟨i, hi⟩ := exists_edge hd hK hc h hrep
    have hg : g i ≠ 0 := by
      intro he
      apply mem_edges.mp hi
      intro x hx
      have hh := hx.2
      rw [he, zero_apply] at hh
      exact False.elim ((hzero i he).ne hh)
    obtain ⟨v, hv, hgv, hne', hsing, hK'⟩ := remove_supporting_edge hd hK hc hs hg
      (fun x hx => (hrep _).mp hx i) (mem_edges.mp hi)
    let d : ι → ℝ := fun j => min (b j) (b j - g j v)
    have hrep' : ∀ x, x ∈ edgeErosion K v ↔ ∀ j, g j x ≤ d j := by
      intro x
      simp only [edgeErosion, mem_ofPred_eq, hrep, map_add, d, le_min_iff,
        le_sub_iff_add_le, forall_and]
    have hzero' : ∀ j, g j = 0 → 0 < d j := by
      intro j hj
      simpa [d, hj] using hzero j hj
    have hi' : i ∉ edges (edgeErosion K v) g d := by
      rw [mem_edges]
      simpa only [not_not, d, hgv, sub_zero, min_self] using hsing
    have hlt : (edges (edgeErosion K v) g d).card < n := by
      refine lt_of_lt_of_le (Finset.card_lt_card ?_) hn
      exact (Finset.ssubset_iff_of_subset (tightened_edges g b v)).mpr ⟨i, hi, hi'⟩
    obtain ⟨m, c, w, hm, hw, hL⟩ := ih _ hlt d (compact_edgeErosion hK v)
      (convex_edgeErosion hc v) (symmetric_edgeErosion hs v) hne' hrep' hzero' le_rfl
    refine ⟨m+1, c, Fin.cons v w, by omega, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa using hv
      · simpa using hw k
    · rw [hK', hL, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, add_assoc,
        add_comm (segment ℝ (0:E) v)]

/-- A full-dimensional centrally symmetric planar polygon is a translate
of a finite Minkowski sum of nonzero segments. -/
theorem segment_decomposition_of_polygon (hd : finrank ℝ E = 2)
    (hV : ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K)
    (hi : (interior K).Nonempty) (hs : CentrallySymmetric K) :
    ∃ (m : ℕ) (c : E) (v : Fin m → E), (∀ i, v i ≠ 0) ∧
      K = {c} + ∑ i, segment ℝ (0:E) (v i) := by
  obtain ⟨V, hV, rfl⟩ := hV
  obtain ⟨p, hp⟩ := hi
  obtain ⟨G, hG, hr⟩ := finite_halfspaces hV rfl hp
  let : Fintype G := hG.fintype
  let g : G → E →L[ℝ] ℝ := fun j => j.val
  let b : G → ℝ := fun j => 1 + g j p
  have hrep : ∀ x, x ∈ convexHull ℝ V ↔ ∀ i, g i x ≤ b i := by
    intro x
    rw [hr]
    simp only [g, b, Subtype.forall, map_sub, sub_le_iff_le_add]
  have hz : ∀ i, g i = 0 → 0 < b i := by
    intro i he
    simp [b, he]
  obtain ⟨m, c, v, _, hv, hK⟩ := peel hd g b (hV.isCompact_convexHull ℝ)
    (convex_convexHull ℝ V) hs ⟨p, interior_subset hp⟩ hrep hz _ le_rfl
  exact ⟨m, c, v, hv, hK⟩

/-- Literal finite Minkowski sum of closed segments. -/
theorem zonotope_of_centrallySymmetric_polygon (hd : finrank ℝ E = 2)
    (hV : ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K)
    (hi : (interior K).Nonempty) (hs : CentrallySymmetric K) :
    IsZonotope K := by
  obtain ⟨m, c, v, _, hK⟩ := segment_decomposition_of_polygon hd hV hi hs
  refine ⟨m+1, Fin.cons c (fun _ : Fin m => (0:E)), Fin.cons c v, ?_⟩
  rw [Fin.sum_univ_succ]
  simpa only [Fin.cons_zero, Fin.cons_succ, segment_same] using hK

end KiwiLean.R403

