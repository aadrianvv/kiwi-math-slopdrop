import KiwiLean.Wave3_7GraftFamily
import KiwiLean.Wave3_7LocalPlacement

/-! Transport prepared caps and their integral interfaces into prescribed
smooth lattice corner charts of a common host. -/
namespace KiwiLean.Wave3_7
open Set
noncomputable section

variable {J : Type*}

def chartHeight (L : LatticeLinearEquiv J) (h : (J → ℝ) →ₗ[ℝ] ℝ) :
    (J → ℝ) →ₗ[ℝ] ℝ := h.comp L.real.toLinearMap

def chartLevel (L : LatticeLinearEquiv J) (t : J → ℤ)
    (h : (J → ℝ) →ₗ[ℝ] ℝ) (a : ℝ) : ℝ := a + chartHeight L h (castPoint t)

theorem chartHeight_apply (L : LatticeLinearEquiv J) (t : J → ℤ)
    (h : (J → ℝ) →ₗ[ℝ] ℝ) (x : J → ℝ) :
    chartHeight L h (L.place t x) = h x + chartHeight L h (castPoint t) := by
  change h (L.real (L.place t x)) = h x + h (L.real (castPoint t))
  rw [L.place_apply,map_add,LinearEquiv.apply_symm_apply,map_add,add_comm]

theorem chart_cap_eq (L : LatticeLinearEquiv J) (t : J → ℤ)
    (h : (J → ℝ) →ₗ[ℝ] ℝ) (R : Set (J → ℝ)) (a : ℝ) :
    graftCap (chartHeight L h) (L.place t '' R) (chartLevel L t h a) =
      L.place t '' graftCap h R a := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := hx.1
    have hh := hx.2
    change chartHeight L h (L.place t y) ≤ chartLevel L t h a at hh
    rw [chartHeight_apply] at hh
    exact ⟨y,⟨hy,le_of_add_le_add_right hh⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    refine ⟨⟨y,hy.1,rfl⟩,?_⟩
    change chartHeight L h (L.place t y) ≤ chartLevel L t h a
    rw [chartHeight_apply]
    exact add_le_add_left (show h y ≤ _ from hy.2) _

private theorem chart_base_eq (L : LatticeLinearEquiv J) (t : J → ℤ)
    (h : (J → ℝ) →ₗ[ℝ] ℝ) (R : Set (J → ℝ)) (a : ℝ) :
    graftBase (chartHeight L h) (L.place t '' R) (chartLevel L t h a) =
      L.place t '' graftBase h R a := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := hx.1
    have hh := hx.2
    change chartHeight L h (L.place t y) = chartLevel L t h a at hh
    rw [chartHeight_apply] at hh
    exact ⟨y,⟨hy,add_right_cancel hh⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    refine ⟨⟨y,hy.1,rfl⟩,?_⟩
    change chartHeight L h (L.place t y) = chartLevel L t h a
    rw [chartHeight_apply,hy.2]
    rfl

private theorem chart_corner_eq (L : LatticeLinearEquiv J) (t : J → ℤ)
    (h : (J → ℝ) →ₗ[ℝ] ℝ) (b : ℝ) {P : Set (J → ℝ)}
    (cover : P ⊆ L.place t '' closedOrthant J)
    (inside : L.place t '' graftCorner h (closedOrthant J) b ⊆ P) :
    graftCorner (chartHeight L h) P (chartLevel L t h b) =
      L.place t '' graftCorner h (closedOrthant J) b := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := cover hx.1
    have hh := hx.2
    change chartHeight L h (L.place t y) ≤ chartLevel L t h b at hh
    rw [chartHeight_apply] at hh
    exact ⟨y,⟨hy,le_of_add_le_add_right hh⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    refine ⟨inside ⟨y,hy,rfl⟩,?_⟩
    change chartHeight L h (L.place t y) ≤ chartLevel L t h b
    rw [chartHeight_apply]
    exact add_le_add_left (show h y ≤ _ from hy.2) _

private theorem chart_section_eq (L : LatticeLinearEquiv J) (t : J → ℤ)
    (h : (J → ℝ) →ₗ[ℝ] ℝ) (b : ℝ) {P : Set (J → ℝ)}
    (cover : P ⊆ L.place t '' closedOrthant J)
    (inside : L.place t '' graftCorner h (closedOrthant J) b ⊆ P) :
    graftSection (chartHeight L h) P (chartLevel L t h b) =
      L.place t '' graftSection h (closedOrthant J) b := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := cover hx.1
    have hh := hx.2
    change chartHeight L h (L.place t y) = chartLevel L t h b at hh
    rw [chartHeight_apply] at hh
    exact ⟨y,⟨hy,add_right_cancel hh⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    refine ⟨inside ⟨y,⟨hy.1,hy.2.le⟩,rfl⟩,?_⟩
    change chartHeight L h (L.place t y) = chartLevel L t h b
    rw [chartHeight_apply,hy.2]
    rfl

variable {Q P₀ : Set (J → ℝ)}

/-- Supply the interface of the simultaneous graft construction by moving
a prepared cap into an integral corner chart of the common host. -/
def PreparedOrthantGraft.toGraftSite (D : PreparedOrthantGraft Q)
    (L : LatticeLinearEquiv J) (t : J → ℤ)
    (cover : P₀ ⊆ L.place t '' closedOrthant J)
    (inside : L.place t '' graftCorner D.height (closedOrthant J) D.cutHeight ⊆ P₀) :
    GraftSite P₀ where
  h := chartHeight L D.height
  R := L.place t '' D.freeRegion
  a := chartLevel L t D.height D.baseHeight
  b := chartLevel L t D.height D.cutHeight
  ordered := add_lt_add_left D.separated _
  convex_nonbase := D.freeConvex.affine_image (L.place t).toAffineMap
  cap_nonempty := by
    rw [chart_cap_eq]
    exact D.capNonempty.image _
  cap_inside := by
    rw [chart_cap_eq]
    exact (image_mono D.capInCorner).trans inside
  retained_inside := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := cover hx.1
    have hh := hx.2
    change chartLevel L t D.height D.cutHeight ≤ chartHeight L D.height (L.place t y) at hh
    rw [chartHeight_apply] at hh
    exact ⟨y,D.retainedInFree ⟨hy,le_of_add_le_add_right hh⟩,rfl⟩
  rational_cap := by
    rw [chart_cap_eq]
    exact L.place_rational t D.capRational
  integral_base := by
    rw [chart_base_eq]
    exact L.place_integral t D.baseIntegral
  integral_corner := by
    rw [chart_corner_eq _ _ _ _ cover inside]
    exact L.place_integral t D.cornerIntegral
  integral_section := by
    rw [chart_section_eq _ _ _ _ cover inside]
    exact L.place_integral t D.sectionIntegral

theorem PreparedOrthantGraft.toGraftSite_count (D : PreparedOrthantGraft Q)
    (L : LatticeLinearEquiv J) (t : J → ℤ)
    (cover : P₀ ⊆ L.place t '' closedOrthant J)
    (inside : L.place t '' graftCorner D.height (closedOrthant J) D.cutHeight ⊆ P₀)
    {k : ℕ} (hk : 0 < k) :
    (D.toGraftSite L t cover inside).capCount k = (dilatedLattice k Q).ncard := by
  unfold GraftSite.capCount PreparedOrthantGraft.toGraftSite
  rw [chart_cap_eq,L.place_count _ _ hk,D.count k hk]

theorem PreparedOrthantGraft.toGraftSite_corner (D : PreparedOrthantGraft Q)
    (L : LatticeLinearEquiv J) (t : J → ℤ)
    (cover : P₀ ⊆ L.place t '' closedOrthant J)
    (inside : L.place t '' graftCorner D.height (closedOrthant J) D.cutHeight ⊆ P₀) :
    let s := D.toGraftSite L t cover inside
    graftCorner s.h P₀ s.b = L.place t '' graftCorner D.height (closedOrthant J) D.cutHeight :=
  chart_corner_eq _ _ _ _ cover inside

/-- A point outside all used closed corner neighborhoods stays in the
deterministic graft family. -/
theorem graftFamily_keeps (L : List (GraftSite P₀)) {P : Set (J → ℝ)} {x : J → ℝ}
    (hx : x ∈ P) (hfar : ∀ s ∈ L, s.b ≤ s.h x) : x ∈ graftFamily L P := by
  induction L generalizing P with
  | nil => exact hx
  | cons s L ih =>
    apply ih
    · exact subset_convexHull ℝ _ (mem_union_right _ (show x ∈ graftHost s.h P s.b from ⟨hx,hfar s (by simp)⟩))
    · exact fun t ht => hfar t (by simp [ht])

/-- The simultaneous disjoint graft agrees with each literal cap below its
base plane. -/
theorem graftFamily_lower (L : List (GraftSite P₀))
    (disj : L.Pairwise fun s t ↦ Disjoint (graftCorner s.h P₀ s.b)
      (graftCorner t.h P₀ t.b))
    {P : Set (J → ℝ)} (hP : Convex ℝ P) (hsub : P ⊆ P₀)
    (hcorner : ∀ s ∈ L, graftCorner s.h P₀ s.b ⊆ P)
    (s : GraftSite P₀) (hs : s ∈ L) :
    graftFamily L P ∩ {x | s.h x < s.a} =
      graftCap s.h s.R s.a ∩ {x | s.h x < s.a} := by
  induction L generalizing P with
  | nil => simp at hs
  | cons t L ih =>
    obtain ⟨hd,hrest⟩ := List.pairwise_cons.mp disj
    let Q := graft t.h P t.R t.a t.b
    have cap_in : graftCap t.h t.R t.a ⊆ P := fun x hx ↦
      hcorner t (by simp) ⟨t.cap_inside hx,hx.2.trans t.ordered.le⟩
    have hQP : Q ⊆ P := graft_subset_host hP cap_in
    have hQ : Convex ℝ Q := graft_convex
    have keep {x : J → ℝ} (hx : x ∈ P) (h : t.b ≤ t.h x) : x ∈ Q :=
      subset_convexHull ℝ _ (Or.inr (show x ∈ graftHost t.h P t.b from ⟨hx,h⟩))
    have unaffected (u : GraftSite P₀) (hu : u ∈ L) :
        graftCorner u.h P₀ u.b ⊆ Q := by
      intro x hx
      apply keep (hcorner u (by simp [hu]) hx)
      by_contra! h
      exact disjoint_left.mp (hd u hu)
        (show x ∈ graftCorner t.h P₀ t.b from ⟨hx.1,h.le⟩) hx
    rcases List.mem_cons.mp hs with eq | hs
    · subst t
      have sub (T : List (GraftSite P₀)) (hT : ∀ u ∈ T, graftCap u.h u.R u.a ⊆ P₀)
          (X : Set (J → ℝ)) (hX : Convex ℝ X) (hX₀ : X ⊆ P₀)
          (hTc : ∀ u ∈ T, graftCorner u.h P₀ u.b ⊆ X)
          (pd : T.Pairwise fun u v ↦ Disjoint (graftCorner u.h P₀ u.b)
            (graftCorner v.h P₀ v.b)) : graftFamily T X ⊆ X := by
        induction T generalizing X with
        | nil => exact Subset.rfl
        | cons u T ihT =>
          obtain ⟨pd₁,pd₂⟩ := List.pairwise_cons.mp pd
          have capX : graftCap u.h u.R u.a ⊆ X := fun y hy ↦
            hTc u (by simp) ⟨hT u (by simp) hy,hy.2.trans u.ordered.le⟩
          have subX := graft_subset_host (b := u.b) hX capX
          apply (ihT (fun v hv ↦ hT v (by simp [hv])) _ graft_convex (subX.trans hX₀)
            (fun v hv y hy ↦ subset_convexHull ℝ _ (Or.inr (show y ∈ graftHost u.h X u.b from
              ⟨hTc v (by simp [hv]) hy,by
                change u.b ≤ u.h y
                by_contra! hh
                exact disjoint_left.mp (pd₁ v hv)
                  (show y ∈ graftCorner u.h P₀ u.b from ⟨hy.1,hh.le⟩) hy⟩))) pd₂).trans subX
      have hKQ := sub L (fun u _ ↦ u.cap_inside) Q hQ (hQP.trans hsub) unaffected hrest
      have low : Q ∩ {x | s.h x ≤ s.a} = graftCap s.h s.R s.a :=
        graft_lower s.convex_nonbase (fun x hx ↦ s.retained_inside ⟨hsub hx.1,hx.2⟩)
      change graftFamily L Q ∩ _ = _
      ext x
      constructor
      · intro hx
        exact ⟨low ▸ (show x ∈ Q ∩ {x | s.h x ≤ s.a} from ⟨hKQ hx.1,(show s.h x < s.a from hx.2).le⟩),hx.2⟩
      · intro hx
        have hxs : x ∈ graftCorner s.h P₀ s.b :=
          ⟨s.cap_inside hx.1,(show s.h x < s.a from hx.2).le.trans s.ordered.le⟩
        refine ⟨graftFamily_keeps L ?_ (fun u hu ↦ ?_),hx.2⟩
        · exact subset_convexHull ℝ _ (Or.inl hx.1)
        · by_contra! h
          exact disjoint_left.mp (hd u hu) hxs
            (show x ∈ graftCorner u.h P₀ u.b from ⟨hxs.1,h.le⟩)
    · exact ih hrest hQ (hQP.trans hsub) unaffected hs

#print axioms graftFamily_lower
#print axioms PreparedOrthantGraft.toGraftSite_count
#print axioms PreparedOrthantGraft.toGraftSite_corner
#print axioms graftFamily_keeps
end
end KiwiLean.Wave3_7
