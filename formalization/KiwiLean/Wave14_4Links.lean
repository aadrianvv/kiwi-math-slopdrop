module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Int.Basic

/-! The Novik–Zheng facet recursion, retention under growth, and link descent. -/
@[expose] public section
namespace KiwiLean.Wave14_4

open Finset

abbrev Facet := Finset ℤ
abbrev FacetFamily := Finset Facet

/-- A face is contained in a facet. This includes the empty face of a nonempty
family. -/
def IsFace (F : FacetFamily) (s : Facet) : Prop := ∃ f ∈ F, s ⊆ f

/-- Facet presentation of the simplicial link of `s`. -/
def facetLink (s : Facet) (F : FacetFamily) : FacetFamily :=
  (F.filter fun f => s ⊆ f).image fun f => f \ s

theorem mem_facetLink {s f : Facet} {F : FacetFamily} :
    f ∈ facetLink s F ↔ ∃ g ∈ F, s ⊆ g ∧ g \ s = f := by
  simp only [facetLink,mem_image,mem_filter,and_assoc]

theorem facetLink_nonempty_iff {s : Facet} {F : FacetFamily} :
    (facetLink s F).Nonempty ↔ IsFace F s := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨g,hg,hs,-⟩ := mem_facetLink.mp hf
    exact ⟨g,hg,hs⟩
  · rintro ⟨g,hg,hs⟩
    exact ⟨g\s,mem_facetLink.mpr ⟨g,hg,hs,rfl⟩⟩

/-- Nested links commute for disjoint link faces. -/
theorem facetLink_assoc {a b : Facet} (h : Disjoint a b) (F : FacetFamily) :
    facetLink a (facetLink b F) = facetLink (a∪b) F := by
  ext f
  simp only [mem_facetLink]
  constructor
  · rintro ⟨g,⟨u,hu,hbu,rfl⟩,hau,rfl⟩
    exact ⟨u,hu,union_subset (hau.trans sdiff_subset) hbu,by ext x; simp [mem_sdiff,not_or,and_assoc,and_comm]⟩
  · rintro ⟨u,hu,hab,rfl⟩
    refine ⟨u\b,⟨u,hu,subset_union_right.trans hab,rfl⟩,?_,by ext x; simp [mem_sdiff,not_or,and_assoc,and_comm]⟩
    exact fun x hx => mem_sdiff.mpr ⟨hab (mem_union_left _ hx),disjoint_left.mp h hx⟩

/-- Add a new apex to each facet. -/
def coneFacets (F : FacetFamily) (v : ℤ) : FacetFamily := F.image (insert v)

def negEmbedding : ℤ ↪ ℤ := ⟨Neg.neg,fun x y h => by change -x = -y at h; omega⟩

def negateFacets (F : FacetFamily) : FacetFamily := F.image fun f => f.map negEmbedding

/-- Ridges incident with exactly one facet are the boundary of the ball. -/
def boundaryRidges (F : FacetFamily) : FacetFamily :=
  (F.biUnion fun f => f.image (fun v => f.erase v)).filter fun r =>
    (F.filter fun f => ∃ v∈f, f.erase v = r).card = 1

/-- All choices of one signed label in each consecutive pair. -/
def signedFacets (start : ℕ) : ℕ → FacetFamily
  | 0 => {∅}
  | k+1 => coneFacets (signedFacets start k) (start+k : ℕ) ∪
      coneFacets (signedFacets start k) (-(start+k : ℕ) : ℤ)

def cycleFacets (n : ℕ) : FacetFamily :=
  let path := ((Finset.range n).filter (fun i => 0 < i)).image (fun i : ℕ => ({(i:ℤ),((i+1:ℕ):ℤ)} : Facet))
  path ∪ negateFacets path ∪ {{(n:ℤ),-1},{-(n:ℤ),1}}

/-- Replace the two prescribed balls by the cones over their boundaries. -/
def growFacets (old ball : FacetFamily) (next : ℕ) : FacetFamily :=
  ((old \ ball) \ negateFacets ball) ∪ coneFacets (boundaryRidges ball) next ∪
    coneFacets (negateFacets (boundaryRidges ball)) (-(next:ℤ))

/-- The nonexceptional clause of the sphere's ball construction. -/
def ordinaryBall (prev : ℕ → ℤ → FacetFamily) (d n : ℕ) (i : ℤ) : FacetFamily :=
  if i<0 then ∅
  else if d=1 then {{-1,(n:ℤ)}}
  else if d=0 ∨ n=0 then ∅
  else coneFacets (prev (d-1) i) n ∪ coneFacets (negateFacets (prev (d-1) (i-1))) (-(n:ℤ))

/-- The exceptional ball is the complement of the nonexceptional ball of
index one less, in the sphere at the same dimension and index. -/
def ballAt (delta : ℕ → FacetFamily) (prev : ℕ → ℤ → FacetFamily)
    (d n : ℕ) (i : ℤ) : FacetFamily :=
  if d%2=1 ∧ i=((d+1)/2 : ℕ) then delta d \ ordinaryBall prev d n (i-1)
  else ordinaryBall prev d n i

/-- Compute all dimensions at one index, working from the previous index.
The exceptional ball only refers to the ordinary ball at the current index. -/
def facetStage : ℕ → (ℕ → FacetFamily) × (ℕ → ℤ → FacetFamily)
  | 0 =>
    let delta := fun d => if d=1 then cycleFacets 0 else ∅
    ⟨delta,fun d i => ballAt delta (fun _ _ => ∅) d 0 i⟩
  | n+1 =>
    let prev := facetStage n
    let delta := fun d =>
      if d=1 then cycleFacets (n+1)
      else if n+1=d+1 then signedFacets 1 (n+1)
      else if d=0 ∨ n+1<d+1 then ∅
      else growFacets (prev.1 d) (prev.2 d ((d-1)/2 : ℕ)) (n+1)
    ⟨delta,fun d i => ballAt delta prev.2 d (n+1) i⟩

/-- Definition 2.6 on `1 ≤ d`, `d+1 ≤ n`, in facet form. Values outside
the source domain are immaterial to the propagation theorems. -/
def deltaFacets (d n : ℕ) : FacetFamily := (facetStage n).1 d

/-- The source balls are represented by their top-dimensional facets. -/
def ballFacets (d n : ℕ) (i : ℤ) : FacetFamily := (facetStage n).2 d i

theorem deltaFacets_eq (d n : ℕ) :
    deltaFacets d n =
      if d=1 then cycleFacets n
      else if n=d+1 then signedFacets 1 n
      else if d=0 ∨ n<d+1 then ∅
      else growFacets (deltaFacets d (n-1)) (ballFacets d (n-1) ((d-1)/2 : ℕ)) n := by
  cases n
  · simp [deltaFacets,facetStage]
  · rfl

private theorem ballFacets_stage (d n : ℕ) (i : ℤ) :
    ballFacets d n i =
      ballAt (fun d => deltaFacets d n) (fun d i => ballFacets d (n-1) i) d n i := by
  cases n
  · by_cases hd : d=1 <;> simp [ballFacets,deltaFacets,facetStage,ballAt,ordinaryBall,hd]
  · rfl

theorem ballFacets_eq (d n : ℕ) (i : ℤ) :
    ballFacets d n i =
      if i<0 then ∅
      else if d%2=1 ∧ i=((d+1)/2 : ℕ) then deltaFacets d n \ ballFacets d n (i-1)
      else if d=1 then {{-1,(n:ℤ)}}
      else if d=0 ∨ n=0 then ∅
      else coneFacets (ballFacets (d-1) (n-1) i) n ∪
        coneFacets (negateFacets (ballFacets (d-1) (n-1) (i-1))) (-(n:ℤ)) := by
  rw [ballFacets_stage d n i]
  unfold ballAt
  by_cases special : d%2=1 ∧ i=((d+1)/2 : ℕ)
  · have hpos : ¬i<0 := by omega
    have prev : ¬(d%2=1 ∧ i-1=((d+1)/2 : ℕ)) := by omega
    rw [ite_eq_left special,ite_eq_right hpos,ite_eq_left special,
      ballFacets_stage d n (i-1),ballAt,ite_eq_right prev]
  · simp only [ite_eq_right special,ordinaryBall]

def lambdaFacets (d n : ℕ) : FacetFamily := facetLink {1,2} (deltaFacets (d+2) (n+2))

/-- Growth in the source range uses the ball of index `⌈D/2⌉−1`. -/
theorem delta_growth {D M : ℕ} (hD : 2 ≤ D) (hM : D+1 ≤ M) :
    deltaFacets D (M+1) = growFacets (deltaFacets D M) (ballFacets D M ((D-1)/2 : ℕ)) (M+1) := by
  rw [deltaFacets_eq]
  simp [show D ≠ 1 by omega,show M ≠ D by omega,show D ≠ 0 by omega,
    show ¬M+1 < D+1 by omega]

private theorem mem_apex_of_mem_cone {F : FacetFamily} {v : ℤ} {f : Facet}
    (hf : f ∈ coneFacets F v) : v∈f := by
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
  exact mem_insert_self _ _

private theorem deleted_has_latest {D M : ℕ} (hD : 2 ≤ D) (hM : 0 < M) {f : Facet}
    (hf : f ∈ ballFacets D M ((D-1)/2 : ℕ)) : (M:ℤ) ∈ f ∨ -(M:ℤ) ∈ f := by
  rw [ballFacets_eq] at hf
  have index : ((D-1)/2 : ℕ) ≠ (D+1)/2 := by omega
  have hguard : ¬(D%2=1 ∧ (((D-1)/2 : ℕ):ℤ) = (↑((D+1)/2) : ℤ)) := by
    intro h
    exact index (Int.natCast_inj.mp h.2)
  rw [ite_eq_right (not_lt.mpr (Int.natCast_nonneg _)),ite_eq_right hguard,
    ite_eq_right (show D ≠ 1 by omega),
    ite_eq_right (show ¬(D=0 ∨ M=0) by omega)] at hf
  rcases mem_union.mp hf with hf | hf
  · exact Or.inl (mem_apex_of_mem_cone hf)
  · exact Or.inr (mem_apex_of_mem_cone hf)

private theorem neg_mem_of_mem {F : FacetFamily} {f : Facet} {v : ℤ} (hf : f ∈ negateFacets F)
    (h : ∀ g ∈ F, v∈g ∨ -v∈g) : v∈f ∨ -v∈f := by
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
  rcases h g hg with hv | hv
  · exact Or.inr (mem_map.mpr ⟨v,hv,rfl⟩)
  · exact Or.inl (mem_map.mpr ⟨-v,hv,Int.neg_neg _⟩)

/-- A facet lacking the newest absolute label cannot be among either of the
two deleted balls. -/
theorem delta_facet_survives_step {D M : ℕ} (hD : 2 ≤ D) (hM : D+1 ≤ M)
    {f : Facet} (hf : f ∈ deltaFacets D M) (hp : (M:ℤ) ∉ f) (hm : -(M:ℤ) ∉ f) :
    f ∈ deltaFacets D (M+1) := by
  rw [delta_growth hD hM,growFacets]
  apply mem_union_left
  apply mem_union_left
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hf,?_⟩,?_⟩
  · exact fun hb => (deleted_has_latest hD (by omega) hb).elim hp hm
  · exact fun hb => (neg_mem_of_mem hb (fun _ => deleted_has_latest hD (by omega))).elim hp hm


private def LabelsBounded (n : ℕ) (F : FacetFamily) : Prop :=
  ∀ f ∈ F, ∀ v ∈ f, v.natAbs ≤ n

private theorem LabelsBounded.mono {n m : ℕ} {F : FacetFamily}
    (hF : LabelsBounded n F) (hn : n ≤ m) : LabelsBounded m F :=
  fun f hf v hv => (hF f hf v hv).trans hn

private theorem labels_union {n : ℕ} {F G : FacetFamily}
    (hF : LabelsBounded n F) (hG : LabelsBounded n G) : LabelsBounded n (F∪G) :=
  fun f hf => (mem_union.mp hf).elim (hF f) (hG f)

private theorem labels_cone {n : ℕ} {F : FacetFamily} {x : ℤ}
    (hF : LabelsBounded n F) (hx : x.natAbs ≤ n) : LabelsBounded n (coneFacets F x) := by
  intro f hf v hv
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
  rcases mem_insert.mp hv with rfl | hv
  · exact hx
  · exact hF g hg _ hv

private theorem labels_negate {n : ℕ} {F : FacetFamily} (hF : LabelsBounded n F) :
    LabelsBounded n (negateFacets F) := by
  intro f hf v hv
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
  change (-u).natAbs ≤ n
  simpa only [Int.natAbs_neg] using hF g hg u hu

private theorem labels_boundary {n : ℕ} {F : FacetFamily} (hF : LabelsBounded n F) :
    LabelsBounded n (boundaryRidges F) := by
  intro f hf v hv
  obtain ⟨g,hg,hf⟩ := mem_biUnion.mp (mem_filter.mp hf).1
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
  exact hF g hg v (mem_of_mem_erase hv)

private theorem labels_signed (start k : ℕ) : LabelsBounded (start+k-1) (signedFacets start k) := by
  induction k with
  | zero =>
    intro f hf v hv
    obtain rfl : f = ∅ := mem_singleton.mp hf
    exact (notMem_empty v hv).elim
  | succ k ih =>
    rw [signedFacets]
    have h : start+k-1 ≤ start+(k+1)-1 := by omega
    exact labels_union
      (labels_cone (ih.mono h) (by rw [Int.natAbs_natCast]; omega))
      (labels_cone (ih.mono h) (by rw [Int.natAbs_neg,Int.natAbs_natCast]; omega))

theorem signed_facet_label_bound {k : ℕ} {f : Facet} (hf : f ∈ signedFacets 1 k)
    {v : ℤ} (hv : v ∈ f) : v.natAbs ≤ k :=
  ((labels_signed 1 k) f hf v hv).trans (by omega)

private theorem labels_cycle (n : ℕ) : LabelsBounded (max n 1) (cycleFacets n) := by
  let path := ((Finset.range n).filter (fun i => 0 < i)).image
    (fun i : ℕ => ({(i:ℤ),((i+1:ℕ):ℤ)} : Facet))
  have hp : LabelsBounded (max n 1) path := by
    intro f hf v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
    have hin := mem_range.mp (mem_filter.mp hi).1
    rcases mem_insert.mp hv with rfl | hv
    · simp; omega
    · obtain rfl := mem_singleton.mp hv
      simp
      omega
  change LabelsBounded (max n 1) (path ∪ negateFacets path ∪ _)
  apply labels_union (labels_union hp (labels_negate hp))
  intro f hf v hv
  rcases mem_insert.mp hf with rfl | hf
  · rcases mem_insert.mp hv with rfl | hv
    · simp
    · obtain rfl := mem_singleton.mp hv
      simp
  · obtain rfl := mem_singleton.mp hf
    rcases mem_insert.mp hv with rfl | hv
    · simp
    · obtain rfl := mem_singleton.mp hv
      simp

private theorem labels_ambient (n : ℕ) :
    (∀ d, LabelsBounded (max n 1) (deltaFacets d n)) ∧
    (∀ d i, LabelsBounded (max n 1) (ballFacets d n i)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hd (d : ℕ) : LabelsBounded (max n 1) (deltaFacets d n) := by
      rw [deltaFacets_eq]
      split
      · exact labels_cycle n
      split
      · exact (labels_signed 1 n).mono (by omega)
      split
      · intro f hf
        exact (notMem_empty f hf).elim
      · rename_i hn
        have earlier := ih (n-1) (by omega)
        have le : max (n-1) 1 ≤ max n 1 := by omega
        rw [growFacets]
        apply labels_union (labels_union _ _) _
        · exact fun f hf => ((earlier.1 d).mono le) f (mem_sdiff.mp (mem_sdiff.mp hf).1).1
        · exact labels_cone (labels_boundary ((earlier.2 d _).mono le)) (by simp)
        · exact labels_cone (labels_negate (labels_boundary ((earlier.2 d _).mono le))) (by simp)
    refine ⟨hd,fun d i => ?_⟩
    rw [ballFacets_eq]
    split
    · intro f hf
      exact (notMem_empty f hf).elim
    split
    · exact fun f hf => hd d f (mem_sdiff.mp hf).1
    split
    · intro f hf v hv
      obtain rfl := mem_singleton.mp hf
      rcases mem_insert.mp hv with rfl | hv
      · simp
      · obtain rfl := mem_singleton.mp hv
        simp
    split
    · intro f hf
      exact (notMem_empty f hf).elim
    · rename_i hn
      have earlier := (ih (n-1) (by omega)).2
      have le : max (n-1) 1 ≤ max n 1 := by omega
      exact labels_union (labels_cone ((earlier (d-1) i).mono le) (by simp))
        (labels_cone (labels_negate ((earlier (d-1) (i-1)).mono le)) (by simp))

/-- All ambient labels are bounded in absolute value by the current index. -/
theorem delta_facet_label_bound {d n : ℕ} (hn : 0 < n) {f : Facet}
    (hf : f ∈ deltaFacets d n) {v : ℤ} (hv : v ∈ f) : v.natAbs ≤ n :=
  ((labels_ambient n).1 d f hf v hv).trans (by omega)

theorem ball_facet_label_bound {d n : ℕ} {i : ℤ} (hn : 0 < n) {f : Facet}
    (hf : f ∈ ballFacets d n i) {v : ℤ} (hv : v ∈ f) : v.natAbs ≤ n :=
  ((labels_ambient n).2 d i f hf v hv).trans (by omega)

/-- A facet that survives the first growth step survives every later step. -/
theorem delta_facet_retained_forever {D M N : ℕ} (hD : 2 ≤ D) (hM : D+1 ≤ M)
    (hN : M ≤ N) {f : Facet} (hf : f ∈ deltaFacets D M) (hs : f ∈ deltaFacets D (M+1)) :
    f ∈ deltaFacets D N := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction k with
  | zero => exact hf
  | succ k ih =>
    cases k with
    | zero => exact hs
    | succ k =>
      apply delta_facet_survives_step hD (by omega) ih
      · intro h
        have := delta_facet_label_bound (by omega : 0 < M) hf h
        rw [Int.natAbs_natCast] at this
        omega
      · intro h
        have := delta_facet_label_bound (by omega : 0 < M) hf h
        rw [Int.natAbs_neg,Int.natAbs_natCast] at this
        omega

/-- A retained facet in the defining edge link is retained at every later
index, using the same vertex labels. -/
theorem lambda_facet_retained_forever {d n m : ℕ} (hn : d+1 ≤ n) (hm : n ≤ m)
    {f : Facet} (hf : f ∈ lambdaFacets d n) (hs : f ∈ lambdaFacets d (n+1)) :
    f ∈ lambdaFacets d m := by
  obtain ⟨g,hg,he,hg'⟩ := mem_facetLink.mp hf
  obtain ⟨g₁,hg₁,he₁,hg₁'⟩ := mem_facetLink.mp hs
  have eq : g = g₁ := calc
    g = (g \ ({1,2} : Facet)) ∪ {1,2} := (sdiff_union_of_subset he).symm
    _ = (g₁ \ ({1,2} : Facet)) ∪ {1,2} := by rw [hg',hg₁']
    _ = g₁ := sdiff_union_of_subset he₁
  subst g₁
  exact mem_facetLink.mpr ⟨g,delta_facet_retained_forever (by omega) (by omega) (by omega) hg
    (by simpa only [Nat.add_assoc,Nat.add_left_comm] using hg₁),he,hg'⟩


/-- Any finite subfamily of retained facets persists at all larger indices. -/
theorem lambda_retained_subset {d n m : ℕ} (hn : d+1 ≤ n) (hm : n ≤ m)
    {F : FacetFamily} (hF : F ⊆ lambdaFacets d n) (hF' : F ⊆ lambdaFacets d (n+1)) :
    F ⊆ lambdaFacets d m :=
  fun _ h => lambda_facet_retained_forever hn hm (hF h) (hF' h)

theorem facetLink_union (a : Facet) (F G : FacetFamily) :
    facetLink a (F∪G) = facetLink a F ∪ facetLink a G := by
  ext f
  simp only [mem_union,mem_facetLink]
  constructor
  · rintro ⟨g,h | h,hs,hg⟩
    · exact Or.inl ⟨g,h,hs,hg⟩
    · exact Or.inr ⟨g,h,hs,hg⟩
  · rintro (⟨g,h,hs,hg⟩ | ⟨g,h,hs,hg⟩)
    · exact ⟨g,Or.inl h,hs,hg⟩
    · exact ⟨g,Or.inr h,hs,hg⟩

theorem facetLink_cone {a : Facet} {v : ℤ} (hv : v ∉ a) (F : FacetFamily) :
    facetLink a (coneFacets F v) = coneFacets (facetLink a F) v := by
  ext f
  constructor
  · intro hf
    obtain ⟨u,hu,hsub,rfl⟩ := mem_facetLink.mp hf
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hu
    have hsub' : a ⊆ g := by
      intro x hx
      exact (mem_insert.mp (hsub hx)).resolve_left (fun he => hv (he ▸ hx))
    exact mem_image.mpr ⟨g\a,mem_facetLink.mpr ⟨g,hg,hsub',rfl⟩,
      (insert_sdiff_of_notMem g hv).symm⟩
  · intro hf
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
    obtain ⟨g,hg,hsub,rfl⟩ := mem_facetLink.mp hu
    exact mem_facetLink.mpr ⟨insert v g,mem_image.mpr ⟨g,hg,rfl⟩,
      hsub.trans (subset_insert _ _),insert_sdiff_of_notMem g hv⟩

private theorem cross_link_edge (r : ℕ) :
    facetLink {1,2} (signedFacets 1 (r+2)) = signedFacets 3 r := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    rw [show r+1+2=(r+2)+1 by omega,signedFacets,facetLink_union,
      facetLink_cone (by simp; omega),facetLink_cone (by simp; omega),ih,signedFacets]
    congr 2 <;> omega

/-- The initial Lambda member is the cross-polytope boundary on signed
absolute labels from 3 through d+3. -/
theorem lambda_initial_cross (d : ℕ) :
    lambdaFacets d (d+1) = signedFacets 3 (d+1) := by
  unfold lambdaFacets
  rw [deltaFacets_eq]
  rw [ite_eq_right (show d+2 ≠ 1 by omega),ite_eq_left (show d+1+2=d+2+1 by omega)]
  exact cross_link_edge (d+1)

#print axioms lambda_retained_subset
#print axioms lambda_initial_cross

end KiwiLean.Wave14_4
