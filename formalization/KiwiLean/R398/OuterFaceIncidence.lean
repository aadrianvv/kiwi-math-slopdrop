import KiwiLean.R398.OuterFaceSides

/-! The two-cell incidence on an open primal edge, the complete
six-cell incidence at a vertex, and the degree-two property of
the exterior boundary graph. -/

namespace KiwiLean.R404.Triangular

open Set Relation Filter
open scoped Classical
noncomputable section

namespace PlaneCell

theorem EdgeBetween.ne_cells {C D : PlaneCell} {a b : Site} (e : EdgeBetween C D a b) : C ≠ D := by
  cases e <;> simp

theorem EdgeBetween.only_incident_openEdge {C D Z : PlaneCell} {a b : Site}
    (e : EdgeBetween C D a b) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hz : edgePoint a b t ∈ Z.region) : Z = C ∨ Z = D := by
  have t0 := ht.1
  have t1 := ht.2
  cases e with
  | diagonal a b =>
    let p : Plane := (a+1-t,b+t)
    have hP : edgePoint (a+1,b) (a,b+1) t = p := by
      apply Prod.ext <;> simp [edgePoint,p,Int.cast_add,sub_eq_add_neg]
    rw [hP] at hz
    rcases incident_cases hz (a := a) (b := b) (by dsimp [p]; linarith) (by dsimp [p]; linarith)
        (by dsimp [p]; linarith) (by dsimp [p]; linarith) with h|h|h|h|h|h|h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · have h' := h.2; dsimp [p] at h'; linarith
    · have h' := h.2; dsimp [p] at h'; linarith
    · have h' := congrArg Prod.fst h.2; simp [p,sitePoint] at h'; linarith
    · have h' := congrArg Prod.fst h.2; simp [p,sitePoint] at h'; linarith
    · have h' := congrArg Prod.fst h.2; simp [p,sitePoint] at h'; linarith
  | vertical a b =>
    let p : Plane := (a,b+t)
    have hP : edgePoint (a,b) (a,b+1) t = p := by
      apply Prod.ext <;> simp [edgePoint,p,Int.cast_add]
    rw [hP] at hz
    rcases incident_cases hz (a := a) (b := b) (by dsimp [p]; linarith) (by dsimp [p]; linarith)
        (by dsimp [p]; linarith) (by dsimp [p]; linarith) with h|h|h|h|h|h|h
    · exact Or.inl h.1
    · have h' := h.2; dsimp [p] at h'; linarith
    · exact Or.inr h.1
    · have h' := h.2; dsimp [p] at h'; linarith
    · have h' := congrArg Prod.snd h.2; simp [p,sitePoint] at h'; linarith
    · have h' := congrArg Prod.snd h.2; simp [p,sitePoint] at h'; linarith
    · have h' := congrArg Prod.snd h.2; simp [p,sitePoint] at h'; linarith
  | horizontal a b =>
    let p : Plane := (a+t,b)
    have hP : edgePoint (a,b) (a+1,b) t = p := by
      apply Prod.ext <;> simp [edgePoint,p,Int.cast_add]
    rw [hP] at hz
    rcases incident_cases hz (a := a) (b := b) (by dsimp [p]; linarith) (by dsimp [p]; linarith)
        (by dsimp [p]; linarith) (by dsimp [p]; linarith) with h|h|h|h|h|h|h
    · exact Or.inl h.1
    · have h' := h.2; dsimp [p] at h'; linarith
    · have h' := h.2; dsimp [p] at h'; linarith
    · exact Or.inr h.1
    · have h' := congrArg Prod.fst h.2; simp [p,sitePoint] at h'; linarith
    · have h' := congrArg Prod.fst h.2; simp [p,sitePoint] at h'; linarith
    · have h' := congrArg Prod.fst h.2; simp [p,sitePoint] at h'; linarith

theorem EdgeBetween.boundary_iff {C D : PlaneCell} {a b : Site} (e : EdgeBetween C D a b)
    {U : Set Site} {z : Site} {r : ℕ} :
    BoundaryDart U z r a b ↔ ¬ (exteriorCell U z r C ↔ exteriorCell U z r D) := by
  refine ⟨?_,fun h => ⟨C,D,Or.inl e,h⟩⟩
  rintro ⟨C',D',e',h⟩ hw
  have hC : edgePoint a b (1/2) ∈ C'.region ∩ D'.region := by
    have hm : edgePoint a b (1/2) ∈ edgeImage a b := ⟨1/2,by norm_num,rfl⟩
    rcases e' with e'|e'
    · exact e'.edge_subset_regions hm
    · exact e'.edge_subset_regions (edgeImage_symm a b ▸ hm)
  rcases e.only_incident_openEdge (by norm_num : (1/2:ℝ) ∈ Ioo 0 1) hC.1 with h₁|h₁ <;>
    rcases e.only_incident_openEdge (by norm_num : (1/2:ℝ) ∈ Ioo 0 1) hC.2 with h₂|h₂
  · have hn := e'.elim EdgeBetween.ne_cells EdgeBetween.ne_cells
    exact hn (h₁.trans h₂.symm)
  · exact h (h₁ ▸ h₂ ▸ hw)
  · exact h (h₁ ▸ h₂ ▸ hw.symm)
  · have hn := e'.elim EdgeBetween.ne_cells EdgeBetween.ne_cells
    exact hn (h₁.trans h₂.symm)

theorem incident_at_vertex {q : Site} {C : PlaneCell} (h : sitePoint q ∈ C.region) :
    ∃ i : Fin 6, star q i = C := by
  obtain ⟨a,b⟩ := q
  rcases incident_cases h (a := a) (b := b) (by simp [sitePoint]) (by simp [sitePoint])
      (by simp [sitePoint]) (by simp [sitePoint]) with h|h|h|h|h|h|h
  · exact ⟨0,h.1.symm⟩
  · exfalso
    have hh := h.2
    simp [sitePoint] at hh
    norm_num at hh
  · exact ⟨1,h.1.symm⟩
  · exact ⟨5,h.1.symm⟩
  · exact ⟨2,h.1.symm⟩
  · exact ⟨4,h.1.symm⟩
  · exact ⟨3,h.1.symm⟩

theorem star_side_cases (q : Site) (i : Fin 6) :
    EdgeBetween (star q i) (star q (i+1)) q (starRay q i) ∨
    EdgeBetween (star q (i+1)) (star q i) q (starRay q i) ∨
    EdgeBetween (star q i) (star q (i+1)) (starRay q i) q ∨
    EdgeBetween (star q (i+1)) (star q i) (starRay q i) q := by
  obtain ⟨a,b⟩ := q
  fin_cases i
  · exact Or.inl (EdgeBetween.vertical a b)
  · refine Or.inr (Or.inl ?_)
    change EdgeBetween (lower (a-1) b) (upper (a-1) b) (a,b) (a-1,b+1)
    simpa only [sub_add_cancel] using EdgeBetween.diagonal (a-1) b
  · refine Or.inr (Or.inr (Or.inl ?_))
    change EdgeBetween (lower (a-1) b) (upper (a-1) (b-1)) (a-1,b) (a,b)
    simpa only [sub_add_cancel] using EdgeBetween.horizontal (a-1) b
  · refine Or.inr (Or.inr (Or.inr ?_))
    change EdgeBetween (lower a (b-1)) (upper (a-1) (b-1)) (a,b-1) (a,b)
    simpa only [sub_add_cancel] using EdgeBetween.vertical a (b-1)
  · refine Or.inr (Or.inr (Or.inl ?_))
    change EdgeBetween (lower a (b-1)) (upper a (b-1)) (a+1,b-1) (a,b)
    simpa only [sub_add_cancel] using EdgeBetween.diagonal a (b-1)
  · exact Or.inr (Or.inl (EdgeBetween.horizontal a b))

theorem starRay_surjective_neighbor {q x : Site} (h : adjacent q x) :
    ∃ i : Fin 6, starRay q i = x := by
  obtain ⟨a,b⟩ := q
  obtain ⟨u,v⟩ := x
  rcases h with h|h|h
  · have hv : v=b := h.2
    rcases abs_choice (u-a) with h₁|h₁
    · have he : u=a+1 := by have H := h.1; dsimp only at H; omega
      exact ⟨5,Prod.ext he.symm hv.symm⟩
    · have he : u=a-1 := by have H := h.1; dsimp only at H; omega
      exact ⟨2,Prod.ext he.symm hv.symm⟩
  · have hu : u=a := h.1
    rcases abs_choice (v-b) with h₁|h₁
    · have he : v=b+1 := by have H := h.2; dsimp only at H; omega
      exact ⟨0,Prod.ext hu.symm he.symm⟩
    · have he : v=b-1 := by have H := h.2; dsimp only at H; omega
      exact ⟨3,Prod.ext hu.symm he.symm⟩
  · have hv : u+v=a+b := h.1
    have hh := h.2
    dsimp only at hh
    rcases abs_choice (u-a) with h₁|h₁
    · exact ⟨4,Prod.ext (by omega : a+1=u) (by omega : b-1=v)⟩
    · exact ⟨1,Prod.ext (by omega : a-1=u) (by omega : b+1=v)⟩

theorem boundary_starRay_iff {U : Set Site} {z q : Site} {r : ℕ} (i : Fin 6) :
    BoundaryDart U z r q (starRay q i) ↔
      ¬ (exteriorCell U z r (star q i) ↔ exteriorCell U z r (star q (i+1))) := by
  rcases star_side_cases q i with e|e|e|e
  · exact e.boundary_iff
  · exact e.boundary_iff.trans (by tauto)
  · exact boundaryDart_symm.trans e.boundary_iff
  · exact boundaryDart_symm.trans (e.boundary_iff.trans (by tauto))

theorem exterior_at_most_one_of_starRay_present {U : Set Site} {z q : Site} {r : ℕ}
    (conn : ConnectedAfterDeletion U) (large : 3 ≤ U.ncard) (i : Fin 6)
    (hq : q∈U) (hp : starRay q i ∈ U) :
    ¬ (exteriorCell U z r (star q i) ∧ exteriorCell U z r (star q (i+1))) := by
  rcases star_side_cases q i with e|e|e|e
  · exact e.not_both_exterior conn large hq hp
  · exact fun h => e.not_both_exterior conn large hq hp h.symm
  · exact e.not_both_exterior conn large hp hq
  · exact fun h => e.not_both_exterior conn large hp hq h.symm

end PlaneCell

end
end KiwiLean.R404.Triangular
