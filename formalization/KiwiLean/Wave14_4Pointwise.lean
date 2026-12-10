module

public import KiwiLean.Wave14_4Boundary
public import KiwiLean.Wave14_4SignedCheck

/-! Pointwise facet tests for the Novik–Zheng recursion. Boundary membership is
computed by counting extensions of the query, without building a facet family. -/

@[expose] public section
namespace KiwiLean.Wave14_4

open Finset

def reflectFacet (f : Facet) : Facet := f.map negEmbedding

theorem mem_reflectFacet {v : ℤ} {f : Facet} :
    v ∈ reflectFacet f ↔ -v ∈ f := by
  simp only [reflectFacet, mem_map]
  constructor
  · rintro ⟨u, hu, he⟩
    change -u = v at he
    simpa [← he] using hu
  · intro hv
    exact ⟨-v, hv, Int.neg_neg v⟩

@[simp] theorem reflectFacet_reflectFacet (f : Facet) : reflectFacet (reflectFacet f) = f := by
  ext x
  simp [mem_reflectFacet]

theorem mem_negateFacets_pointwise {f : Facet} {F : FacetFamily} :
    f ∈ negateFacets F ↔ reflectFacet f ∈ F := by
  rw [negateFacets, mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    change reflectFacet (reflectFacet g) ∈ F
    simpa only [reflectFacet_reflectFacet] using hg
  · intro hf
    exact ⟨reflectFacet f, hf, reflectFacet_reflectFacet f⟩

/-- Test coning even if the apex already occurs in the family. -/
def conePointMem (p : Facet → Bool) (apex : ℤ) (f : Facet) : Bool :=
  decide (apex ∈ f) && (p (f.erase apex) || p f)

theorem conePointMem_correct {p : Facet → Bool} {F : FacetFamily}
    (h : ∀ f, p f = true ↔ f ∈ F) (apex : ℤ) (f : Facet) :
    conePointMem p apex f = true ↔ f ∈ coneFacets F apex := by
  simp only [conePointMem, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, h, coneFacets,
    mem_image]
  constructor
  · rintro ⟨ha, hf | hf⟩
    · exact ⟨f.erase apex, hf, insert_erase ha⟩
    · exact ⟨f, hf, insert_eq_self.mpr ha⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨mem_insert_self _ _, ?_⟩
    by_cases ha : apex ∈ g
    · exact Or.inr (by rwa [insert_eq_self.mpr ha])
    · exact Or.inl (by rwa [erase_insert ha])

def intervalLabels (bound : ℕ) : Finset ℤ :=
  (range (2*bound+1)).map ⟨fun i : ℕ => (i:ℤ) - bound, by intro i j h; dsimp at h; omega⟩

theorem mem_intervalLabels_iff {bound : ℕ} {v : ℤ} :
    v ∈ intervalLabels bound ↔ v.natAbs ≤ bound := by
  simp only [intervalLabels, mem_map, mem_range, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i, hi, he⟩
    omega
  · intro hv
    refine ⟨(v + bound).toNat, by omega, by omega⟩

/-- A ridge is on the boundary if it has exactly one extending label. -/
def ridgePointMem (bound : ℕ) (p : Facet → Bool) (r : Facet) : Bool :=
  decide (((intervalLabels bound).filter fun v =>
    v ∉ r ∧ p (insert v r) = true).card = 1)

theorem ridgePointMem_correct {bound : ℕ} {p : Facet → Bool} {F : FacetFamily}
    (h : ∀ f, p f = true ↔ f ∈ F)
    (hBound : ∀ f ∈ F, ∀ v ∈ f, v.natAbs ≤ bound) (r : Facet) :
    ridgePointMem bound p r = true ↔ r ∈ boundaryRidges F := by
  rw [ridgePointMem, decide_eq_true_eq, card_eq_one_iff_existsUnique, mem_boundaryRidges_iff]
  apply existsUnique_congr
  intro v
  simp only [mem_filter, mem_intervalLabels_iff, h]
  exact ⟨And.right, fun hv => ⟨hBound _ hv.2 _ (mem_insert_self _ _), hv⟩⟩

private theorem ridge_bound {F : FacetFamily} {bound : ℕ}
    (h : ∀ f ∈ F, ∀ v ∈ f, v.natAbs ≤ bound) :
    ∀ f ∈ boundaryRidges F, ∀ v ∈ f, v.natAbs ≤ bound := by
  intro f hf v hv
  obtain ⟨x, hx, _⟩ := mem_boundaryRidges_iff.mp hf
  exact h _ hx.2 v (mem_insert_of_mem hv)

private theorem reflect_bound {F : FacetFamily} {bound : ℕ}
    (h : ∀ f ∈ F, ∀ v ∈ f, v.natAbs ≤ bound) :
    ∀ f ∈ negateFacets F, ∀ v ∈ f, v.natAbs ≤ bound := by
  intro f hf v hv
  simpa only [Int.natAbs_neg] using
    h _ (mem_negateFacets_pointwise.mp hf) (-v) (mem_reflectFacet.mpr (by simpa using hv))

/-- The old-facet test and the two apex tests in one growth step. -/
def growPointMem (old ball : Facet → Bool) (next : ℕ) (f : Facet) : Bool :=
  (old f && !ball f && !ball (reflectFacet f)) ||
    (decide ((next : ℤ) ∈ f) && ridgePointMem (next-1) ball (f.erase (next : ℤ))) ||
    (decide (-(next : ℤ) ∈ f) &&
      ridgePointMem (next-1) ball (reflectFacet (f.erase (-(next : ℤ)))))

theorem growPointMem_correct {old ball : Facet → Bool} {F B : FacetFamily} {next : ℕ}
    (hOld : ∀ f, old f = true ↔ f ∈ F) (hBall : ∀ f, ball f = true ↔ f ∈ B)
    (hnext : 0 < next) (hBound : ∀ f ∈ B, ∀ v ∈ f, v.natAbs ≤ next-1) (f : Facet) :
    growPointMem old ball next f = true ↔ f ∈ growFacets F B next := by
  have hR := ridgePointMem_correct hBall hBound
  have cap := ridge_bound hBound
  have capNeg := reflect_bound cap
  have noPos {g} (hg : g ∈ boundaryRidges B) : (next : ℤ) ∉ g := by
    intro hn
    have h := cap g hg _ hn
    simp at h
    omega
  have noNeg {g} (hg : g ∈ negateFacets (boundaryRidges B)) : -(next : ℤ) ∉ g := by
    intro hn
    have h := capNeg g hg _ hn
    simp at h
    omega
  simp [growPointMem, growFacets, cone_mem_erase_iff (fun _ hg => noPos hg),
    cone_mem_erase_iff (fun _ hg => noNeg hg), hOld, hBall, hR, mem_negateFacets_pointwise,
    Bool.eq_false_iff, or_assoc]

def ordinaryPointMem (prev : ℕ → ℤ → Facet → Bool) (d n : ℕ) (i : ℤ) (f : Facet) : Bool :=
  if i < 0 then false
  else if d = 1 then decide (f = {-1,(n:ℤ)})
  else if d = 0 ∨ n = 0 then false
  else conePointMem (prev (d-1) i) n f ||
    conePointMem (fun g => prev (d-1) (i-1) (reflectFacet g)) (-(n:ℤ)) f

private theorem ordinaryPointMem_correct {prev : ℕ → ℤ → Facet → Bool}
    {P : ℕ → ℤ → FacetFamily} (hp : ∀ d i f, prev d i f = true ↔ f ∈ P d i)
    (d n : ℕ) (i : ℤ) (f : Facet) :
    ordinaryPointMem prev d n i f = true ↔ f ∈ ordinaryBall P d n i := by
  simp only [ordinaryPointMem, ordinaryBall]
  split_ifs
  · simp
  · simp
  · simp
  · rw [Bool.or_eq_true, conePointMem_correct (hp _ _),
      conePointMem_correct (fun g => (hp _ _ _).trans mem_negateFacets_pointwise.symm), ← mem_union]

def ballPointAt (delta : ℕ → Facet → Bool) (prev : ℕ → ℤ → Facet → Bool)
    (d n : ℕ) (i : ℤ) (f : Facet) : Bool :=
  if d%2=1 ∧ i=((d+1)/2 : ℕ) then delta d f && !ordinaryPointMem prev d n (i-1) f
  else ordinaryPointMem prev d n i f

private theorem ballPointAt_correct {delta : ℕ → Facet → Bool} {prev : ℕ → ℤ → Facet → Bool}
    {D : ℕ → FacetFamily} {P : ℕ → ℤ → FacetFamily}
    (hd : ∀ d f, delta d f = true ↔ f ∈ D d)
    (hp : ∀ d i f, prev d i f = true ↔ f ∈ P d i)
    (d n : ℕ) (i : ℤ) (f : Facet) :
    ballPointAt delta prev d n i f = true ↔ f ∈ ballAt D P d n i := by
  simp only [ballPointAt, ballAt]
  split_ifs
  · simp [hd, Bool.eq_false_iff, ordinaryPointMem_correct hp]
  · exact ordinaryPointMem_correct hp d n i f

/-- Generate only functions that test facets. The stage recursion has the same dependencies as
the facet-family recursion, but a query only explores possible extensions of its own ridges. -/
def pointStage : ℕ → (ℕ → Facet → Bool) × (ℕ → ℤ → Facet → Bool)
  | 0 =>
    let delta := fun d f => if d = 1 then decide (f ∈ cycleFacets 0) else false
    ⟨delta, fun d i f => ballPointAt delta (fun _ _ _ => false) d 0 i f⟩
  | n+1 =>
    let prev := pointStage n
    let delta := fun d f =>
      if d=1 then decide (f ∈ cycleFacets (n+1))
      else if n+1=d+1 then signedCheck (n+1) f
      else if d=0 ∨ n+1<d+1 then false
      else growPointMem (prev.1 d) (prev.2 d ((d-1)/2 : ℕ)) (n+1) f
    ⟨delta, fun d i f => ballPointAt delta prev.2 d (n+1) i f⟩

def deltaPointMem (d n : ℕ) (f : Facet) : Bool := (pointStage n).1 d f

def ballPointMem (d n : ℕ) (i : ℤ) (f : Facet) : Bool := (pointStage n).2 d i f

private theorem pointStage_correct (n : ℕ) :
    (∀ d f, deltaPointMem d n f = true ↔ f ∈ deltaFacets d n) ∧
      (∀ d i f, ballPointMem d n i f = true ↔ f ∈ ballFacets d n i) := by
  induction n with
  | zero =>
    have hd (d f) : deltaPointMem d 0 f = true ↔ f ∈ deltaFacets d 0 := by
      by_cases h : d = 1 <;> simp [deltaPointMem, pointStage, deltaFacets, facetStage, h]
    exact ⟨hd, fun d i f => ballPointAt_correct hd (fun _ _ _ => by simp) d 0 i f⟩
  | succ n ih =>
    have hd (d f) : deltaPointMem d (n+1) f = true ↔ f ∈ deltaFacets d (n+1) := by
      rw [deltaFacets_eq]
      simp only [deltaPointMem, pointStage]
      split_ifs with h₁ h₂ h₃
      · simp
      · exact signedCheck_iff _ _
      · simp
      · have hn : 0 < n := by omega
        rw [Nat.add_sub_cancel]
        apply growPointMem_correct (ih.1 d) (ih.2 d _) (by omega)
        intro g hg v hv
        simpa only [Nat.add_sub_cancel] using ball_facet_label_bound hn hg hv
    exact ⟨hd, fun d i f => ballPointAt_correct hd ih.2 d (n+1) i f⟩

theorem deltaPointMem_correct (d n : ℕ) (f : Facet) :
    deltaPointMem d n f = true ↔ f ∈ deltaFacets d n :=
  (pointStage_correct n).1 d f

theorem ballPointMem_correct (d n : ℕ) (i : ℤ) (f : Facet) :
    ballPointMem d n i f = true ↔ f ∈ ballFacets d n i :=
  (pointStage_correct n).2 d i f

/-- A concrete Lambda facet can be queried by inserting the two link labels. -/
def lambdaPointMem (d n : ℕ) (f : Facet) : Bool :=
  decide (Disjoint f ({1,2} : Facet)) && deltaPointMem (d+2) (n+2) (f ∪ {1,2})

theorem lambdaPointMem_correct (d n : ℕ) (f : Facet) :
    lambdaPointMem d n f = true ↔ f ∈ lambdaFacets d n := by
  simp [lambdaPointMem, lambdaFacets, mem_facetLink_iff_disjoint_union, deltaPointMem_correct]

/-- The queried faces must be facets at the two consecutive source indices. -/
def retainedPointMem (fs : List (List ℤ)) (d n : ℕ) : Bool :=
  fs.all (fun f => lambdaPointMem d n f.toFinset && lambdaPointMem d (n+1) f.toFinset)

theorem retainedPointMem_correct (fs : List (List ℤ)) (d n : ℕ) :
    retainedPointMem fs d n = true ↔
      ∀ f ∈ fs, f.toFinset ∈ lambdaFacets d n ∧ f.toFinset ∈ lambdaFacets d (n+1) := by
  simp [retainedPointMem, List.all_eq_true, lambdaPointMem_correct]

#print axioms retainedPointMem_correct
#print axioms lambdaPointMem_correct

end KiwiLean.Wave14_4
