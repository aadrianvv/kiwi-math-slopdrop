import KiwiLean.Wave3_7ChartCut
import KiwiLean.Wave3_7ChartGraft

/-! Generators can be tracked through the simultaneous construction:
truncation contributes only its section, and grafting adds only its cap
and its integral interface. -/
namespace KiwiLean.Wave3_7
open Set
noncomputable section

variable {J : Type*}

def GeneratedIn (P A : Set (J → ℝ)) : Prop :=
  P = convexHull ℝ (P ∩ A)

theorem generatedIn_of_hull {P A V : Set (J → ℝ)}
    (hP : P = convexHull ℝ V) (hV : V ⊆ A) : GeneratedIn P A := by
  apply Subset.antisymm
  · intro x hx
    have incl : V ⊆ P ∩ A := fun v hv ↦ ⟨hP.symm ▸ subset_convexHull ℝ V hv,hV hv⟩
    exact convexHull_mono incl (hP ▸ hx)
  · exact convexHull_min inter_subset_left (hP ▸ convex_convexHull ℝ V)

theorem GeneratedIn.mono {P A B : Set (J → ℝ)} (h : GeneratedIn P A) (hAB : A ⊆ B) :
    GeneratedIn P B :=
  generatedIn_of_hull h (inter_subset_right.trans hAB)


theorem GeneratedIn.of_integral {P A : Set (J → ℝ)}
    (hP : IsIntegralPolytope P) (hA : range (castPoint (J := J)) ⊆ A) : GeneratedIn P A := by
  obtain ⟨V,hV⟩ := hP
  exact generatedIn_of_hull hV ((image_subset_range _ _).trans hA)

theorem GeneratedIn.hull_union {P Q A : Set (J → ℝ)}
    (hP : GeneratedIn P A) (hQ : GeneratedIn Q A) : GeneratedIn (convexHull ℝ (P ∪ Q)) A := by
  apply generatedIn_of_hull (V := (P ∩ A) ∪ (Q ∩ A)) _ (union_subset inter_subset_right inter_subset_right)
  conv_lhs => rw [show P = _ from hP,show Q = _ from hQ]
  rw [convexHull_convexHull_union_left,convexHull_convexHull_union_right]

theorem GeneratedIn.truncate {P A : Set (J → ℝ)} (hP : GeneratedIn P A)
    (h : (J → ℝ) →ₗ[ℝ] ℝ) (b : ℝ) (hS : GeneratedIn (graftSection h P b) A) :
    GeneratedIn (graftHost h P b) A := by
  let V := (P ∩ A) ∩ {x | b ≤ h x}
  apply generatedIn_of_hull (V := V ∪ (graftSection h P b ∩ A)) _
    (union_subset (inter_subset_left.trans inter_subset_right) inter_subset_right)
  have he := graft_host_eq_hull h (P ∩ A) b
  rw [← show P = _ from hP] at he
  rw [he]
  conv_lhs => rw [show graftSection h P b = _ from hS,convexHull_convexHull_union_right]

variable [Fintype J]
variable {P₀ : Set (J → ℝ)}

theorem cutFamily_generators
    (h₀ : IsIntegralPolytope P₀) (hcv : Convex ℝ P₀)
    (L : List (ChartCutSite P₀)) (hd : L.Pairwise fun s t ↦ Disjoint s.neighborhood t.neighborhood)
    (A : Set (J → ℝ)) (hA : range (castPoint (J := J)) ⊆ A)
    (hS : ∀ s ∈ L, GeneratedIn
      (s.chart.place s.apex '' graftSection (cutHeightOn J s.p) (closedOrthant J) s.offset) A) :
    GeneratedIn (cutFamily L P₀) A := by
  induction L with
  | nil => exact GeneratedIn.of_integral h₀ hA
  | cons s L ih =>
    obtain ⟨hd₁,hd₂⟩ := List.pairwise_cons.mp hd
    let P := cutFamily L P₀
    obtain ⟨hsub,_,_,hkeep,_⟩ := cut_family_count h₀ hcv L hd₂
    have hc : s.neighborhood ⊆ P := fun _ hx ↦ hkeep _ (s.inside hx)
      (fun t ht hxt ↦ disjoint_left.mp (hd₁ t ht) hx hxt)
    let h := cutHeightOn J s.p
    let H := chartHeight s.chart h
    let b := chartLevel s.chart s.apex h s.offset
    have eq (x : J → ℝ) : h ((s.chart.place s.apex).symm x) =
        H x - H (castPoint s.apex) := by
      rw [s.chart.place_symm_apply]
      exact map_sub H _ _
    have hsec : graftSection H P b = s.chart.place s.apex '' graftSection h (closedOrthant J) s.offset := by
      ext x
      constructor
      · intro hx
        obtain ⟨y,hy,rfl⟩ := s.cover (hsub hx.1)
        have h₁ : H ((s.chart.place s.apex) y) = b := hx.2
        rw [chartHeight_apply] at h₁
        exact ⟨y,⟨hy,add_right_cancel h₁⟩,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        refine ⟨hc ⟨y,⟨hy.1,hy.2.le⟩,rfl⟩,?_⟩
        change H ((s.chart.place s.apex) y) = b
        rw [chartHeight_apply,hy.2]
        rfl
    have cut_eq : s.cut P = graftHost H P b := by
      ext x
      change (x ∈ P ∧ (s.offset:ℝ) ≤ h ((s.chart.place s.apex).symm x)) ↔ x ∈ graftHost H P b
      rw [eq]
      exact and_congr_right (fun _ ↦ le_sub_iff_add_le)
    change GeneratedIn (s.cut P) A
    rw [cut_eq]
    exact (ih hd₂ (fun t ht ↦ hS t (List.mem_cons_of_mem _ ht))).truncate H b
      (hsec.symm ▸ hS s List.mem_cons_self)

omit [Fintype J] in
theorem graftFamily_generators
    (L : List (GraftSite P₀))
    (hd : L.Pairwise fun s t ↦ Disjoint (graftCorner s.h P₀ s.b) (graftCorner t.h P₀ t.b))
    (A : Set (J → ℝ)) (hA : range (castPoint (J := J)) ⊆ A)
    {P : Set (J → ℝ)} (hP : Convex ℝ P) (hsub : P ⊆ P₀) (hgen : GeneratedIn P A)
    (hcorner : ∀ s ∈ L, graftCorner s.h P₀ s.b ⊆ P)
    (hcap : ∀ s ∈ L, GeneratedIn (graftCap s.h s.R s.a) A) :
    GeneratedIn (graftFamily L P) A := by
  induction L generalizing P with
  | nil => exact hgen
  | cons s L ih =>
    obtain ⟨hd₁,hd₂⟩ := List.pairwise_cons.mp hd
    let Q := graft s.h P s.R s.a s.b
    have cap_in : graftCap s.h s.R s.a ⊆ P := fun _ hx ↦
      hcorner s List.mem_cons_self ⟨s.cap_inside hx,hx.2.trans s.ordered.le⟩
    have hQP : Q ⊆ P := graft_subset_host hP cap_in
    have sec : graftSection s.h P s.b = graftSection s.h P₀ s.b := by
      ext x
      exact ⟨fun hx ↦ ⟨hsub hx.1,hx.2⟩,fun hx ↦
        ⟨hcorner s List.mem_cons_self ⟨hx.1,hx.2.le⟩,hx.2⟩⟩
    apply ih hd₂ graft_convex (hQP.trans hsub)
    · exact (hcap s List.mem_cons_self).hull_union
        (hgen.truncate s.h s.b (GeneratedIn.of_integral (sec.symm ▸ s.integral_section) hA))
    · intro t ht x hx
      have far : s.b ≤ s.h x := by
        by_contra! h
        exact disjoint_left.mp (hd₁ t ht) (show x ∈ graftCorner s.h P₀ s.b from ⟨hx.1,h.le⟩) hx
      exact subset_convexHull ℝ _ (Or.inr (show x ∈ graftHost s.h P s.b from
        ⟨hcorner t (List.mem_cons_of_mem _ ht) hx,far⟩))
    · exact fun t ht ↦ hcap t (List.mem_cons_of_mem _ ht)

#print axioms cutFamily_generators
#print axioms graftFamily_generators
end
end KiwiLean.Wave3_7
