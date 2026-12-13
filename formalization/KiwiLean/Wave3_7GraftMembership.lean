import KiwiLean.Wave3_7ChartGraft

/-! Disjoint grafts admit a pointwise description in the fixed original
host. This makes their order immaterial and transports the simultaneous
operation under symmetries of the list of patches. -/
namespace KiwiLean.Wave3_7
open Set
noncomputable section

variable {J : Type*} {H : Set (J → ℝ)}

/-- The fixed allowable set for a graft: its cap, its connector to the
reference host, and the unchanged half-space beyond the section. -/
def GraftSite.patch (s : GraftSite H) : Set (J → ℝ) :=
  graftCap s.h s.R s.a ∪ graftConnector s.h H s.R s.a s.b ∪ {x | s.b ≤ s.h x}

/-- Express the simultaneous convex graft as intersection with the fixed
patches; the argument remains valid if the initial host has other,
disjoint cuts. -/
theorem graftFamily_mem_iff
    (L : List (GraftSite H))
    (hdisj : L.Pairwise fun s t ↦ Disjoint (graftCorner s.h H s.b) (graftCorner t.h H t.b))
    {P : Set (J → ℝ)} (hP : Convex ℝ P) (hsub : P ⊆ H)
    (hcorner : ∀ s ∈ L, graftCorner s.h H s.b ⊆ P)
    (u : J → ℝ) (hu : u ∈ P) (hfar : ∀ s ∈ L, s.b ≤ s.h u) (x : J → ℝ) :
    x ∈ graftFamily L P ↔ x ∈ P ∧ ∀ s ∈ L, x ∈ s.patch := by
  induction L generalizing P with
  | nil => simp [graftFamily]
  | cons s L ih =>
    obtain ⟨hd,hrest⟩ := List.pairwise_cons.mp hdisj
    let Q := graft s.h P s.R s.a s.b
    have cap_in : graftCap s.h s.R s.a ⊆ P := fun _ hx ↦
      hcorner s List.mem_cons_self ⟨s.cap_inside hx,hx.2.trans s.ordered.le⟩
    have hQP : Q ⊆ P := graft_subset_host hP cap_in
    have top_in : graftHost s.h P s.b ⊆ s.R :=
      fun x hx ↦ s.retained_inside ⟨hsub hx.1,hx.2⟩
    have sec : graftSection s.h P s.b = graftSection s.h H s.b := by
      ext y
      exact ⟨fun hy ↦ ⟨hsub hy.1,hy.2⟩,fun hy ↦
        ⟨hcorner s List.mem_cons_self ⟨hy.1,hy.2.le⟩,hy.2⟩⟩
    have conn : graftConnector s.h P s.R s.a s.b = graftConnector s.h H s.R s.a s.b := by
      unfold graftConnector
      rw [sec]
    have huTop : u ∈ graftHost s.h P s.b := ⟨hu,hfar s List.mem_cons_self⟩
    have keep {y : J → ℝ} (hy : y ∈ P) (h : s.b ≤ s.h y) : y ∈ Q :=
      subset_convexHull ℝ _ (Or.inr (show y ∈ graftHost s.h P s.b from ⟨hy,h⟩))
    obtain ⟨eq,_,_,_,_⟩ := graft_decomposition hP s.convex_nonbase cap_in top_in
      s.cap_nonempty ⟨u,huTop⟩ s.ordered
    have ex : Q = graftCap s.h s.R s.a ∪ graftConnector s.h H s.R s.a s.b ∪
        graftHost s.h P s.b := by
      change graft s.h P s.R s.a s.b = _ at eq
      rw [← conn]
      exact eq
    have hQ : x ∈ Q ↔ x ∈ P ∧ x ∈ s.patch := by
      constructor
      · intro hx
        refine ⟨hQP hx,?_⟩
        rw [ex] at hx
        exact hx.elim Or.inl (fun h ↦ Or.inr h.2)
      · rintro ⟨hx,hh⟩
        rw [ex]
        exact hh.elim Or.inl (fun h ↦ Or.inr ⟨hx,h⟩)
    have untouched (t : GraftSite H) (ht : t ∈ L) :
        graftCorner t.h H t.b ⊆ Q := by
      intro y hy
      apply keep (hcorner t (List.mem_cons_of_mem _ ht) hy)
      by_contra! h
      exact disjoint_left.mp (hd t ht)
        (show y ∈ graftCorner s.h H s.b from ⟨hy.1,h.le⟩) hy
    change x ∈ graftFamily L Q ↔ _
    rw [ih hrest graft_convex (hQP.trans hsub) untouched (keep hu huTop.2)
      (fun t ht ↦ hfar t (List.mem_cons_of_mem _ ht)),hQ]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

#print axioms graftFamily_mem_iff
end
end KiwiLean.Wave3_7
