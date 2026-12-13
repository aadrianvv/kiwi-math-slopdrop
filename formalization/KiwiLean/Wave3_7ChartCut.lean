import KiwiLean.Wave3_7CutGeometry

/-! Transport strict rational cuts into integral corner charts.
The finite family proof preserves all points outside the chosen neighborhoods. -/
namespace KiwiLean.Wave3_7
open Finset Set
noncomputable section

variable {J : Type*}

private def LatticeLinearEquiv.reverse (L : LatticeLinearEquiv J) : LatticeLinearEquiv J where
  integer := L.integer.symm
  rational := L.rational.symm
  real := L.real.symm
  int_cast := fun z => by
    apply L.real.injective
    rw [LinearEquiv.apply_symm_apply,L.int_cast,LinearEquiv.apply_symm_apply]
  rat_cast := fun q => by
    apply L.real.injective
    rw [LinearEquiv.apply_symm_apply,L.rat_cast,LinearEquiv.apply_symm_apply]

private theorem inverse_chart (L : LatticeLinearEquiv J) (t : J → ℤ) :
    (L.place t).symm = L.reverse.place (-L.integer t) := by
  apply AffineEquiv.ext
  intro x
  rw [L.place_symm_apply,LatticeLinearEquiv.place_apply]
  change L.real (x - castPoint t) = castPoint (-L.integer t) + L.real x
  rw [map_sub,L.int_cast]
  have h : castPoint (-L.integer t) = -castPoint (L.integer t) := by
    ext j
    simp [castPoint]
  rw [h]
  abel

variable [Fintype J]

/-- Every strict-cut neighborhood at slope p≥1 fits into the coordinate box
of radius M, including the boundary plane. -/
theorem cut_neighborhood_subset_box (p M : ℕ) (hp : 0 < p) :
    graftCorner (cutHeightOn J p) (closedOrthant J) M ⊆
      {x | ∀ j, 0 ≤ x j ∧ x j ≤ (M : ℝ)} := by
  intro x hx j
  have hn := hx.1
  have hsum : 0 ≤ ∑ i, x i := sum_nonneg (fun i _ => hn i)
  have he := hx.2
  change cutHeightOn J p x ≤ (M : ℝ) at he
  rw [cutHeightOn_eval] at he
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨hn j,?_⟩
  calc
    _ ≤ ∑ i, x i := single_le_sum (fun i _ => hn i) (mem_univ j)
    _ ≤ _ := (le_mul_of_one_le_left hsum hp').trans he

/-- A legal strict cut at a chart of the original host. -/
structure ChartCutSite (P₀ : Set (J → ℝ)) where
  chart : LatticeLinearEquiv J
  apex : J → ℤ
  p : ℕ
  offset : ℕ
  denominatorPositive : 0 < p
  offsetPositive : 0 < offset
  cover : P₀ ⊆ chart.place apex '' closedOrthant J
  inside : chart.place apex '' graftCorner (cutHeightOn J p) (closedOrthant J) offset ⊆ P₀

variable {P₀ : Set (J → ℝ)}

def ChartCutSite.neighborhood (c : ChartCutSite P₀) : Set (J → ℝ) :=
  c.chart.place c.apex '' graftCorner (cutHeightOn J c.p) (closedOrthant J) c.offset

def ChartCutSite.cut (c : ChartCutSite P₀) (P : Set (J → ℝ)) : Set (J → ℝ) :=
  P ∩ {x | (c.offset : ℝ) ≤ cutHeightOn J c.p ((c.chart.place c.apex).symm x)}

def ChartCutSite.removedCount (c : ChartCutSite P₀) (k : ℕ) : ℕ :=
  Nat.card (StrictCut (Fintype.card J) c.p (c.offset*k))

theorem ChartCutSite.cut_keeps (c : ChartCutSite P₀) {P : Set (J → ℝ)}
    (hsub : P ⊆ P₀) : P \ c.neighborhood ⊆ c.cut P := by
  intro x hx
  refine ⟨hx.1,?_⟩
  obtain ⟨y,hy,rfl⟩ := c.cover (hsub hx.1)
  change (c.offset : ℝ) ≤ cutHeightOn J c.p ((c.chart.place c.apex).symm (c.chart.place c.apex y))
  rw [AffineEquiv.symm_apply_apply]
  by_contra! h
  exact hx.2 ⟨y,⟨hy,h.le⟩,rfl⟩

/-- The transported strict cut is convex and rational and removes
the exact dilated lattice counts of the strict simplex. -/
theorem ChartCutSite.cut_count (c : ChartCutSite P₀) (h₀ : IsIntegralPolytope P₀)
    {P : Set (J → ℝ)} (hP : IsRationalPolytope P) (hPc : Convex ℝ P) (hsub : P ⊆ P₀)
    (hloc : c.neighborhood ⊆ P) :
    IsRationalPolytope (c.cut P) ∧ Convex ℝ (c.cut P) ∧
      ∀ k : ℕ, 0 < k → (dilatedLattice k (c.cut P)).ncard + c.removedCount k =
        (dilatedLattice k P).ncard := by
  let e := c.chart.place c.apex
  let Ploc := e.symm '' P
  let P₀loc := e.symm '' P₀
  let h := cutHeightOn J c.p
  let Kloc := graftHost h Ploc c.offset
  have hback (X : Set (J → ℝ)) : e '' (e.symm '' X) = X := by
    rw [image_image]
    simp
  have hPr : IsRationalPolytope Ploc := by
    dsimp [Ploc,e]
    rw [inverse_chart]
    exact c.chart.reverse.place_rational _ hP
  have hP₀ : IsIntegralPolytope P₀loc := by
    dsimp [P₀loc,e]
    rw [inverse_chart]
    exact c.chart.reverse.place_integral _ h₀
  have hconv : Convex ℝ Ploc := hPc.affine_image e.symm.toAffineMap
  have hcorner : graftCorner h Ploc c.offset = graftCorner h (closedOrthant J) c.offset := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hh⟩
      obtain ⟨u,hu,rfl⟩ := c.cover (hsub hy)
      exact ⟨by simpa [e],hh⟩
    · intro hx
      have hy : e x ∈ P := hloc ⟨x,hx,rfl⟩
      exact ⟨⟨e x,hy,e.symm_apply_apply x⟩,hx.2⟩
  obtain ⟨hrat,hc,hcount⟩ := fitted_cut_count_on J c.p c.offset
    c.denominatorPositive c.offsetPositive Ploc hPr hconv P₀loc hP₀ (image_mono hsub) hcorner
  have he : c.cut P = e '' Kloc := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x,⟨⟨x,hx.1,rfl⟩,hx.2⟩,e.apply_symm_apply x⟩
    · rintro ⟨y,⟨⟨z,hz,rfl⟩,hh⟩,rfl⟩
      rw [AffineEquiv.apply_symm_apply]
      exact ⟨hz,hh⟩
  rw [he]
  refine ⟨c.chart.place_rational c.apex hrat,hc.affine_image e.toAffineMap,?_⟩
  intro k hk
  unfold ChartCutSite.removedCount
  rw [c.chart.place_count _ _ hk,← hback P,c.chart.place_count _ _ hk]
  exact hcount k hk

/-- Apply the finite list of strict cuts, always retaining the cut boundary. -/
def cutFamily (L : List (ChartCutSite P₀)) (P : Set (J → ℝ)) : Set (J → ℝ) :=
  match L with
  | [] => P
  | s::L => s.cut (cutFamily L P)

theorem mem_cutFamily_iff (L : List (ChartCutSite P₀)) (P : Set (J → ℝ)) (x : J → ℝ) :
    x ∈ cutFamily L P ↔ x ∈ P ∧ ∀ s ∈ L,
      (s.offset:ℝ) ≤ cutHeightOn J s.p ((s.chart.place s.apex).symm x) := by
  induction L with
  | nil => simp [cutFamily]
  | cons s L ih =>
    change (x ∈ cutFamily L P ∧ _) ↔ _
    rw [ih]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-- The cut family preserves every unused point. Disjointness guarantees
each cut sees its original closed corner neighborhood. -/
theorem cut_family_count (h₀ : IsIntegralPolytope P₀) (hconv : Convex ℝ P₀)
    (L : List (ChartCutSite P₀)) (hdisj : L.Pairwise fun s t => Disjoint s.neighborhood t.neighborhood) :
    let K := cutFamily L P₀
    K ⊆ P₀ ∧ IsRationalPolytope K ∧ Convex ℝ K ∧
      (∀ x ∈ P₀, (∀ s ∈ L, x ∉ s.neighborhood) → x ∈ K) ∧
      ∀ k : ℕ, 0 < k → (dilatedLattice k K).ncard +
        (L.map fun s => s.removedCount k).sum = (dilatedLattice k P₀).ncard := by
  induction L with
  | nil =>
    exact ⟨Subset.rfl,h₀.isRationalPolytope,hconv,fun x hx _ => hx,by simp [cutFamily]⟩
  | cons s L ih =>
    obtain ⟨hd,hrest⟩ := List.pairwise_cons.mp hdisj
    obtain ⟨hsub,hPr,hPc,hkeep,hcount⟩ := ih hrest
    have hc : s.neighborhood ⊆ cutFamily L P₀ := by
      intro x hx
      exact hkeep x (s.inside hx) (fun t ht hxt => disjoint_left.mp (hd t ht) hx hxt)
    obtain ⟨hrat,hc',hcounts⟩ := s.cut_count h₀ hPr hPc hsub hc
    have hret : s.cut (cutFamily L P₀) ⊆ P₀ := inter_subset_left.trans hsub
    refine ⟨hret,hrat,hc',?_,?_⟩
    · intro x hx hfar
      exact s.cut_keeps hsub ⟨hkeep x hx (fun t ht => hfar t (by simp [ht])),hfar s (by simp)⟩
    · intro k hk
      simp only [cutFamily,List.map_cons,List.sum_cons]
      have h1 := hcount k hk
      have h2 := hcounts k hk
      omega

#print axioms cut_neighborhood_subset_box
#print axioms ChartCutSite.cut_count
#print axioms cut_family_count
end
end KiwiLean.Wave3_7
