import KiwiLean.Nill.Wave1_1FaceCover
import KiwiLean.Nill.Wave1_1FacesOfFaces

open Set
namespace KiwiLean.Wave1_1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem exposed_normal_form {P F : Set E} (hF : IsExposed ℝ P F)
    (hn : F.Nonempty) :
    ∃ (f : StrongDual ℝ E) (b : ℝ), (∀ x ∈ P, f x ≤ b) ∧
      F = P ∩ {x | f x = b} := by
  obtain ⟨f,he⟩ := hF hn
  obtain ⟨a,ha⟩ := hn
  have hap : a ∈ P ∧ ∀ y ∈ P, f y ≤ f a := by rwa [he] at ha
  refine ⟨f,f a,hap.2,?_⟩
  rw [he]
  ext x
  exact ⟨fun ⟨hx,h⟩ => ⟨hx,(hap.2 x hx).antisymm (h _ hap.1)⟩,
    fun ⟨hx,h⟩ => ⟨hx,fun y hy => (hap.2 y hy).trans_eq h.symm⟩⟩

omit [FiniteDimensional ℝ E] in
private theorem exposed_of_le {P : Set E} (l : StrongDual ℝ E) (c : ℝ)
    (hl : ∀ x ∈ P, l x ≤ c) : IsExposed ℝ P (P ∩ {x | l x = c}) := by
  rintro ⟨a,haP,ha⟩
  change l a = c at ha
  refine ⟨l,?_⟩
  ext x
  exact ⟨fun ⟨hx,h⟩ => ⟨hx,fun y hy => (hl y hy).trans_eq h.symm⟩,
    fun ⟨hx,h⟩ => ⟨hx,(hl x hx).antisymm (ha ▸ h a haP)⟩⟩

omit [FiniteDimensional ℝ E] in
/-- An exposed face of an exposed face is exposed in a finite convex hull. -/
theorem exposed_transitive_polytope {I : Type*} [Fintype I] (v : I → E)
    {G H : Set E} (hG : IsExposed ℝ (convexHull ℝ (range v)) G)
    (hH : IsExposed ℝ G H) : IsExposed ℝ (convexHull ℝ (range v)) H := by
  classical
  intro hn
  have hgn : G.Nonempty := hn.mono hH.subset
  obtain ⟨f,b,hfb,hg⟩ := exposed_normal_form hG hgn
  obtain ⟨g,c,hgc,hh⟩ := exposed_normal_form hH hn
  have hv (i : I) : v i ∈ convexHull ℝ (range v) := subset_convexHull ℝ _ ⟨i,rfl⟩
  have hfb' : ∀ i, f (v i) ≤ b := fun i => hfb _ (hv i)
  have hgc' : ∀ i, f (v i) = b → g (v i) ≤ c := fun i hi => hgc _ (hg ▸ ⟨hv i,hi⟩)
  obtain ⟨δ,_,hbnd,heq⟩ := lexicographic_support_on_vertices v f.toLinearMap g.toLinearMap b c hfb' hgc'
  let l : StrongDual ℝ E := f + δ • g
  have hk : H = convexHull ℝ (range v) ∩ {x | l x = b + δ*c} := by
    rw [hh,hg]
    change (convexHull ℝ (range v) ∩ {x | f.toLinearMap x = b}) ∩
      {x | g.toLinearMap x = c} = convexHull ℝ (range v) ∩ {x | l.toLinearMap x = b + δ*c}
    rw [← convexHull_exposed_eq (range v) f.toLinearMap b
      (by rintro _ ⟨i,rfl⟩; exact hfb' i), ← convexHull_exposed_eq (range v ∩ {x | f.toLinearMap x = b}) g.toLinearMap c
      (by rintro _ ⟨⟨i,rfl⟩,hi⟩; exact hgc' i hi),
      ← convexHull_exposed_eq (range v) l.toLinearMap (b+δ*c)
      (by rintro _ ⟨i,rfl⟩; exact hbnd i)]
    congr 1
    ext x
    exact ⟨by rintro ⟨⟨⟨i,rfl⟩,h₁⟩,h₂⟩; exact ⟨⟨i,rfl⟩,(heq i).mpr ⟨h₁,h₂⟩⟩,
      by rintro ⟨⟨i,rfl⟩,h⟩; obtain ⟨h₁,h₂⟩ := (heq i).mp h; exact ⟨⟨⟨i,rfl⟩,h₁⟩,h₂⟩⟩
  have hbound : ∀ x ∈ convexHull ℝ (range v), l x ≤ b+δ*c :=
    convexHull_min (by rintro _ ⟨i,rfl⟩; exact hbnd i)
      (convex_halfSpace_le l.toLinearMap.isLinear _)
  exact (hk ▸ exposed_of_le l _ hbound) hn

/-- Every cover in the nonempty exposed-face poset has dimension difference one. -/
theorem exposed_face_cover_dim {I : Type*} [Fintype I] (v : I → E)
    {F G : Set E}
    (hF : IsExposed ℝ (convexHull ℝ (range v)) F)
    (hG : IsExposed ℝ (convexHull ℝ (range v)) G)
    (hn : F.Nonempty) (hFG : F ⊂ G)
    (hcover : ¬ ∃ H : Set E, IsExposed ℝ (convexHull ℝ (range v)) H ∧ F ⊂ H ∧ H ⊂ G) :
    Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ G) := by
  classical
  have hsub := (Set.ssubset_iff_subset_ne.mp hFG).1
  have hne := (Set.ssubset_iff_subset_ne.mp hFG).2
  have hFr := hF.mono hG.subset hsub
  have hlt := exposed_face_dimension_lt hFr hn hne
  apply (Nat.succ_le_of_lt hlt).antisymm
  by_contra! hd
  obtain ⟨f,b,hfb,hg⟩ := exposed_normal_form hG (hn.mono hsub)
  let J := {i : I // f (v i) = b}
  let w : J → E := fun i => v i
  have hv (i : I) : v i ∈ convexHull ℝ (range v) := subset_convexHull ℝ _ ⟨i,rfl⟩
  have hr : range w = range v ∩ {x | f x = b} := by
    ext x
    exact ⟨by rintro ⟨⟨i,hi⟩,rfl⟩; exact ⟨⟨i,rfl⟩,hi⟩,
      by rintro ⟨⟨i,rfl⟩,hi⟩; exact ⟨⟨i,hi⟩,rfl⟩⟩
  have hGh : convexHull ℝ (range w) = G := by
    rw [hr,hg]
    exact convexHull_exposed_eq (range v) f.toLinearMap b (by rintro _ ⟨i,rfl⟩; exact hfb _ (hv i))
  obtain ⟨H,hH,hFH,hHG⟩ := exists_exposed_of_dimension_gap w (hGh ▸ hFr) hn (hGh ▸ hd)
  rw [hGh] at hH hHG
  exact hcover ⟨H,exposed_transitive_polytope v hG hH,hFH,hHG⟩

#print axioms exposed_face_cover_dim
end KiwiLean.Wave1_1
