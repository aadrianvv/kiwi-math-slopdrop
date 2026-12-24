import KiwiLean.Wave3_7LatticePoly
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! A face meeting the unchanged region of a convex cut can use the
affine span of the old exposed face, even when its vertices were cut off. -/
namespace KiwiLean.R001

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a point in the unchanged open region, an exposing functional also
maximizes on the original convex body. The original exposed face is
contained in the affine span of the new exposed face. -/
theorem exposed_locality_of_mem {H K O : Set E} (hH : Convex ℝ H)
    (hO : IsOpen O) (hkeep : H ∩ O ⊆ K) {x : E} (hx : x ∈ K) (hxH : x ∈ H) (hxO : x ∈ O)
    (L : E →L[ℝ] ℝ) (hxmax : ∀ y ∈ K, L y ≤ L x) :
    (∀ y ∈ H, L y ≤ L x) ∧
      {y ∈ H | L y = L x} ⊆ affineSpan ℝ {y ∈ K | L y = L x} := by
  have pick (y : E) (hy : y ∈ H) :
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x + t • (y-x) ∈ K := by
    have hc : Continuous (fun t : ℝ ↦ x + t • (y-x)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ho := hO.preimage hc
    have hz : (0 : ℝ) ∈ (fun t : ℝ ↦ x + t • (y-x)) ⁻¹' O := by simpa using hxO
    obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho 0 hz
    let t := min (ε/2) (1/2)
    have ht : 0 < t := by dsimp [t]; positivity
    have ht1 : t < 1 := (min_le_right ..).trans_lt (by norm_num)
    have htε : t < ε := (min_le_left ..).trans_lt (by linarith)
    refine ⟨t,ht,ht1,hkeep ⟨hH.add_smul_sub_mem hxH hy ⟨ht.le,ht1.le⟩, he ?_⟩⟩
    simpa [Real.dist_eq, abs_of_pos ht] using htε
  have maxH (y : E) (hy : y ∈ H) : L y ≤ L x := by
    obtain ⟨t,ht,_,hp⟩ := pick y hy
    have hh := hxmax _ hp
    simp only [map_add,map_smul, map_sub, smul_eq_mul] at hh
    by_contra! h
    linarith [mul_pos ht (sub_pos.mpr h)]
  refine ⟨maxH,?_⟩
  intro y hy
  obtain ⟨t,ht,_,hp⟩ := pick y hy.1
  let A := affineSpan ℝ {y ∈ K | L y = L x}
  have xA : x ∈ A := subset_affineSpan ℝ _ ⟨hx,rfl⟩
  have zA : x + t • (y-x) ∈ A := subset_affineSpan ℝ _ ⟨hp,by simp [hy.2]⟩
  have hdir := AffineSubspace.vsub_mem_direction zA xA
  have hdir' : t • (y-x) ∈ A.direction := by
    change x + t • (y-x) - x ∈ A.direction at hdir
    simpa only [add_sub_cancel_left] using hdir
  have hdiff : y-x ∈ A.direction := (Submodule.smul_mem_iff _ ht.ne').mp hdir'
  have hyA := AffineSubspace.vadd_mem_of_mem_direction hdiff xA
  change y-x+x ∈ A at hyA
  change y ∈ A
  simpa only [sub_add_cancel] using hyA

/-- At a point in the unchanged open region of a cut, the original face
lies in the affine span of the remaining exposed face. -/
theorem exposed_locality {H K O : Set E} (hH : Convex ℝ H) (hKH : K ⊆ H)
    (hO : IsOpen O) (hkeep : H ∩ O ⊆ K) {x : E} (hx : x ∈ K) (hxO : x ∈ O)
    (L : E →L[ℝ] ℝ) (hxmax : ∀ y ∈ K, L y ≤ L x) :
    (∀ y ∈ H, L y ≤ L x) ∧
      {y ∈ H | L y = L x} ⊆ affineSpan ℝ {y ∈ K | L y = L x} :=
  exposed_locality_of_mem hH hO hkeep hx (hKH hx) hxO L hxmax

/-- A closed exposed face of a local piece remains exposed in a convex
global body if the two bodies agree in an open neighborhood of that face. -/
theorem exposed_of_local_agreement {B K F O : Set E} (hK : Convex ℝ K)
    (hF : IsExposed ℝ B F) (hclosed : IsClosed F) (hO : IsOpen O) (hFO : F ⊆ O)
    (hagree : B ∩ O = K ∩ O) : IsExposed ℝ K F := by
  intro hn
  obtain ⟨x,hx⟩ := hn
  obtain ⟨L,hFL⟩ := hF ⟨x,hx⟩
  have hxB : x ∈ B := hF.subset hx
  have hxO := hFO hx
  have hxK : x ∈ K := (hagree ▸ (show x ∈ B ∩ O from ⟨hxB,hxO⟩)).1
  have hmaxB : ∀ y ∈ B, L y ≤ L x := (hFL ▸ hx).2
  have back : K ∩ O ⊆ B := fun y hy ↦ (hagree.symm ▸ hy).1
  have hmaxK := (exposed_locality_of_mem hK hO back hxB hxK hxO L hmaxB).1
  let G := {y ∈ K | L y = L x}
  have eqB : F = {y ∈ B | L y = L x} := by
    ext y
    constructor
    · intro hy
      have hyB := hF.subset hy
      exact ⟨hyB,le_antisymm (hmaxB y hyB) ((hFL ▸ hy).2 x hxB)⟩
    · intro hy
      rw [hFL]
      exact ⟨hy.1,fun t ht ↦ (hmaxB t ht).trans_eq hy.2.symm⟩
  have hsub : F ⊆ G := by
    intro y hy
    have h := eqB ▸ hy
    exact ⟨(hagree ▸ (show y ∈ B ∩ O from ⟨h.1,hFO hy⟩)).1,h.2⟩
  have hlocal : G ∩ O ⊆ F := by
    rintro y ⟨hy,hyO⟩
    rw [eqB]
    exact ⟨back ⟨hy.1,hyO⟩,hy.2⟩
  have hcon : IsPreconnected G :=
    (hK.inter (convex_hyperplane L.toLinearMap.isLinear (L x))).isPreconnected
  have hg : G ⊆ F := by
    intro y hy
    by_contra hnF
    have hcover : G ⊆ O ∪ Fᶜ := fun t _ ↦ em (t ∈ F) |>.elim
      (fun ht ↦ Or.inl (hFO ht)) Or.inr
    obtain ⟨z,hz,hzO,hzF⟩ := hcon O Fᶜ hO hclosed.isOpen_compl hcover
      ⟨x,hsub hx,hxO⟩ ⟨y,hy,hnF⟩
    exact hzF (hlocal ⟨hz,hzO⟩)
  refine ⟨L, (Subset.antisymm hsub hg).trans ?_⟩
  ext y
  exact ⟨fun hy ↦ ⟨hy.1,fun t ht ↦ (hmaxK t ht).trans_eq hy.2.symm⟩,
    fun hy ↦ ⟨hy.1,le_antisymm (hmaxK y hy.1) (hy.2 x hxK)⟩⟩

open KiwiLean.Wave3_7

/-- An exposed face meeting the unchanged open region has a lattice point
in its affine span, with no necessary lattice point on the face itself. -/
theorem affineSpan_exposed_lattice {J : Type*} [Fintype J] {H K O : Set (J → ℝ)}
    (hH : IsIntegralPolytope H) (hKH : K ⊆ H) (hO : IsOpen O) (hkeep : H ∩ O ⊆ K)
    {x : J → ℝ} (hx : x ∈ K) (hxO : x ∈ O) (L : (J → ℝ) →L[ℝ] ℝ)
    (hxmax : ∀ y ∈ K, L y ≤ L x) :
    ∃ z : J → ℤ, castPoint z ∈ affineSpan ℝ {y ∈ K | L y = L x} := by
  obtain ⟨V,rfl⟩ := hH
  let S := castPoint '' (V : Set (J → ℤ))
  have hV : V.Nonempty := by
    by_contra! hV
    simpa [hV] using hKH hx
  obtain ⟨z,hz,hzmax⟩ := Finset.exists_max_image V (fun v ↦ L (castPoint v)) hV
  obtain ⟨hmax,hspan⟩ := exposed_locality (convex_convexHull ℝ S) hKH hO hkeep hx hxO L hxmax
  have hzH : castPoint z ∈ convexHull ℝ S := subset_convexHull ℝ _ ⟨z,hz,rfl⟩
  have sub : convexHull ℝ S ⊆ {y | L y ≤ L (castPoint z)} := by
    apply convexHull_min
    · rintro _ ⟨v,hv,rfl⟩
      exact hzmax v hv
    · exact convex_halfSpace_le L.toLinearMap.isLinear _
  exact ⟨z,hspan ⟨hzH,le_antisymm (hmax _ hzH) (sub (hKH hx))⟩⟩

/-- If a nonempty face misses the unchanged region, connectedness confines
it to a single site among finitely many disjoint closed neighborhoods. -/
theorem subset_single_site {X I : Type*} [TopologicalSpace X] [Finite I]
    (N : I → Set X) (closed : ∀ i, IsClosed (N i))
    (disj : ∀ i j, i ≠ j → Disjoint (N i) (N j))
    {F : Set X} (hF : IsPreconnected F) (hne : F.Nonempty) (h : F ⊆ ⋃ i, N i) :
    ∃ i, F ⊆ N i := by
  classical
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,hi⟩ := mem_iUnion.mp (h hx)
  let W := ⋃ j : {j // j ≠ i}, N j.val
  have hc : IsClosed W := isClosed_iUnion_of_finite (fun j ↦ closed j.val)
  have hdis : Disjoint (N i) W := by
    refine Set.disjoint_left.mpr fun y hy hyW ↦ ?_
    obtain ⟨j,hj⟩ := mem_iUnion.mp hyW
    exact Set.disjoint_left.mp (disj i j.val (Ne.symm j.property)) hy hj
  refine ⟨i,?_⟩
  intro y hy
  by_contra hn
  have hFW : F ⊆ Wᶜ ∪ (N i)ᶜ := by
    intro z _
    by_cases hz : z ∈ N i
    · exact Or.inl (fun hw ↦ Set.disjoint_left.mp hdis hz hw)
    · exact Or.inr hz
  obtain ⟨z,hz,hzW,hzi⟩ := hF _ _ hc.isOpen_compl (closed i).isOpen_compl hFW
    ⟨x,hx,fun hw ↦ Set.disjoint_left.mp hdis hi hw⟩ ⟨y,hy,hn⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (h hz)
  by_cases he : j = i
  · exact hzi (he ▸ hj)
  · exact hzW (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)

#print axioms exposed_locality
#print axioms exposed_of_local_agreement
#print axioms affineSpan_exposed_lattice
#print axioms subset_single_site
end KiwiLean.R001
