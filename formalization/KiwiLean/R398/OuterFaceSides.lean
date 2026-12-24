import KiwiLean.R398.OuterFaceStar

/-! A primal edge is exterior-facing exactly when its two incident
literal triangular cells have different exterior status. The
geometric edge belongs to the actual topological frontier in
that case, including endpoints. -/

namespace KiwiLean.R404.Triangular

open Set Relation Filter
open scoped Classical
noncomputable section

namespace PlaneCell

theorem EdgeBetween.adjacent {C D : PlaneCell} {a b : Site} (e : EdgeBetween C D a b) :
    adjacent a b := by cases e <;> simp [Triangular.adjacent]; omega

theorem exists_edgeBetween_of_adjacent {a b : Site} (h : adjacent a b) :
    ∃ C D : PlaneCell, EdgeBetween C D a b ∨ EdgeBetween C D b a := by
  obtain ⟨x,y⟩ := a
  obtain ⟨u,v⟩ := b
  rcases h with h|h|h
  · have hh : v=y := h.2
    subst v
    rcases abs_choice (u-x) with h₁|h₁
    · have h₂ : u=x+1 := by have H := h.1; dsimp only at H; omega
      subst u
      exact ⟨_,_,Or.inl (EdgeBetween.horizontal x y)⟩
    · have h₂ : x=u+1 := by have H := h.1; dsimp only at H; omega
      subst x
      exact ⟨_,_,Or.inr (EdgeBetween.horizontal u y)⟩
  · have hh : u=x := h.1
    subst u
    rcases abs_choice (v-y) with h₁|h₁
    · have h₂ : v=y+1 := by have H := h.2; dsimp only at H; omega
      subst v
      exact ⟨_,_,Or.inl (EdgeBetween.vertical x y)⟩
    · have h₂ : y=v+1 := by have H := h.2; dsimp only at H; omega
      subst y
      exact ⟨_,_,Or.inr (EdgeBetween.vertical x v)⟩
  · have hh : u+v=x+y := h.1
    have H := h.2
    dsimp only at H
    rcases abs_choice (u-x) with h₁|h₁
    · have h₂ : u=x+1 := by omega
      have h₃ : y=v+1 := by omega
      subst u; subst y
      exact ⟨_,_,Or.inr (EdgeBetween.diagonal x v)⟩
    · have h₂ : x=u+1 := by omega
      have h₃ : v=y+1 := by omega
      subst x; subst v
      exact ⟨_,_,Or.inl (EdgeBetween.diagonal u y)⟩

theorem EdgeBetween.edge_subset_regions {C D : PlaneCell} {a b : Site} (e : EdgeBetween C D a b) :
    edgeImage a b ⊆ C.region ∩ D.region := by
  rintro p ⟨t,ht,rfl⟩
  cases e <;>
    simp only [edgePoint,region,mem_inter_iff,mem_ofPred_eq,Int.cast_add,Int.cast_sub,Int.cast_one] <;>
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> linarith [ht.1,ht.2]

private theorem openEdge_off_absent_trace {U : Set Site} {a b : Site} (ab : adjacent a b)
    (hn : ¬ (a∈U ∧ b∈U)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    edgePoint a b t ∉ latticeGraphTrace U := by
  intro h
  obtain ⟨e,he⟩ := mem_iUnion.mp h
  let w := edgePoint a b t
  have hw : w ∈ edgeImage a b := ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩
  obtain ⟨x,hx,hx'⟩ := adjacent_edge_images_nonempty_implies_common_site ab e.property.2.2 ⟨w,hw,he⟩
  obtain ⟨y,hy,_,hxy,hEq⟩ := edgeImage_with_common_source ab hx
  obtain ⟨z,hz,_,hxz,hEq'⟩ := edgeImage_with_common_source e.property.2.2 hx'
  by_cases hyz : y=z
  · rw [hyz] at hy
    have haV : a∈U := by
      by_cases h : a=x
      · rcases (show x=e.val.1 ∨ x=e.val.2 by simpa using hx') with ex|ex
        · exact (h.trans ex).symm ▸ e.property.1
        · exact (h.trans ex).symm ▸ e.property.2.1
      · have hb : a=z := by
          have ha' : x ≠ z := adjacent_ne hxz
          simp only [mem_insert_iff,mem_singleton_iff] at hx hy
          have h₁ := hx.resolve_left (Ne.symm h)
          exact (hy.resolve_right (fun h₂ => ha' (h₁.trans h₂.symm))).symm
        rcases (show z=e.val.1 ∨ z=e.val.2 by simpa using hz) with ez|ez
        · exact (hb.trans ez).symm ▸ e.property.1
        · exact (hb.trans ez).symm ▸ e.property.2.1
    have hbV : b∈U := by
      by_cases h : b=x
      · rcases (show x=e.val.1 ∨ x=e.val.2 by simpa using hx') with ex|ex
        · exact (h.trans ex).symm ▸ e.property.1
        · exact (h.trans ex).symm ▸ e.property.2.1
      · have ha' : b=z := by
          have hb' : x ≠ z := adjacent_ne hxz
          simp only [mem_insert_iff,mem_singleton_iff] at hx hy
          have h₁ := hx.resolve_right (Ne.symm h)
          exact (hy.resolve_left (fun h₂ => hb' (h₁.trans h₂.symm))).symm
        rcases (show z=e.val.1 ∨ z=e.val.2 by simpa using hz) with ez|ez
        · exact (ha'.trans ez).symm ▸ e.property.1
        · exact (ha'.trans ez).symm ▸ e.property.2.1
    exact hn ⟨haV,hbV⟩
  · rw [hEq] at hw
    rw [hEq'] at he
    have hwx : w = sitePoint x := edgeImage_common_source_inter_subset hxy hxz hyz ⟨hw,he⟩
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact ht.1.ne' (edgePoint_injective (adjacent_ne ab) (hwx.trans (edgePoint_zero _ _).symm))
    · exact ht.2.ne (edgePoint_injective (adjacent_ne ab) (hwx.trans (edgePoint_one _ _).symm))

theorem EdgeBetween.same_exterior_if_absent {C D : PlaneCell} {a b : Site} (e : EdgeBetween C D a b)
    {U : Set Site} {z : Site} {r : ℕ} (h : ¬ (a∈U ∧ b∈U)) :
    exteriorCell U z r C ↔ exteriorCell U z r D := by
  let t : ℝ := 1/2
  let w := edgePoint a b t
  have ht : t ∈ Ioo (0:ℝ) 1 := by norm_num [t]
  have hw := openEdge_off_absent_trace e.adjacent h ht
  have hm := e.edge_subset_regions (show w ∈ edgeImage a b from ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩)
  exact ⟨fun hC => exteriorCell_of_region hm.2 (exteriorCell_region_off_trace hm.1 hw hC),
    fun hD => exteriorCell_of_region hm.1 (exteriorCell_region_off_trace hm.2 hw hD)⟩

theorem EdgeBetween.not_both_exterior {C D : PlaneCell} {a b : Site} (e : EdgeBetween C D a b)
    {U : Set Site} {z : Site} {r : ℕ} (conn : ConnectedAfterDeletion U) (large : 3 ≤ U.ncard)
    (ha : a∈U) (hb : b∈U) : ¬ (exteriorCell U z r C ∧ exteriorCell U z r D) := by
  rintro ⟨hC,hD⟩
  exact not_joined_across_biconnected_edge conn large e ha hb
    (strictRegion_subset_region C (barycenter_strict C))
    (strictRegion_subset_region D (barycenter_strict D)) (hC.symm.trans hD)

theorem frontier_outerFace_subset_trace {U : Set Site} (fU : U.Finite) (z : Site) (r : ℕ) :
    frontier (latticeOuterFace U z r) ⊆ latticeGraphTrace U := by
  intro p hp
  by_contra hn
  have hO := isOpen_latticeOuterFace fU z r
  have hnO : p ∉ latticeOuterFace U z r := by
    exact fun h => hp.2 (hO.interior_eq.symm ▸ h)
  let N := pathComponentIn (latticeGraphTrace U)ᶜ p
  have hN := (isClosed_latticeGraphTrace fU).isOpen_compl.pathComponentIn p
  have hpN : p ∈ N := JoinedIn.refl hn
  have hs : N ⊆ (latticeOuterFace U z r)ᶜ := fun x hx hx' => hnO (hx'.trans (JoinedIn.symm hx))
  have hclos : p ∈ closure (latticeOuterFace U z r) := hp.1
  obtain ⟨w,hw,hwo⟩ := ((mem_closure_iff_frequently.mp hclos).and_eventually (hN.mem_nhds hpN)).exists
  exact hs hwo hw

/-- Boundary edges of the actual finite graph, defined by the
different statuses of the two neighboring triangular cells. -/
def BoundaryDart (U : Set Site) (z : Site) (r : ℕ) (a b : Site) : Prop :=
  ∃ C D : PlaneCell, (EdgeBetween C D a b ∨ EdgeBetween C D b a) ∧
    ¬ (exteriorCell U z r C ↔ exteriorCell U z r D)

theorem boundaryDart_symm {U : Set Site} {z a b : Site} {r : ℕ} :
    BoundaryDart U z r a b ↔ BoundaryDart U z r b a := by
  simp only [BoundaryDart,or_comm]

theorem boundaryDart_present {U : Set Site} {z a b : Site} {r : ℕ}
    (h : BoundaryDart U z r a b) : a∈U ∧ b∈U ∧ adjacent a b := by
  obtain ⟨C,D,hE,h⟩ := h
  rcases hE with e|e
  · exact ⟨(not_not.mp (mt e.same_exterior_if_absent h)).1,
      (not_not.mp (mt e.same_exterior_if_absent h)).2,e.adjacent⟩
  · exact ⟨(not_not.mp (mt e.same_exterior_if_absent h)).2,
      (not_not.mp (mt e.same_exterior_if_absent h)).1,adjacent_symm e.adjacent⟩

theorem boundaryDart_subset_frontier {U : Set Site} {z a b : Site} {r : ℕ}
    (h : BoundaryDart U z r a b) : edgeImage a b ⊆ frontier (latticeOuterFace U z r) := by
  have ⟨ha,hb,hAdj⟩ := boundaryDart_present h
  obtain ⟨C,D,hE,hh⟩ := h
  have hs : edgeImage a b ⊆ C.region ∩ D.region := by
    rcases hE with e|e
    · exact e.edge_subset_regions
    · exact edgeImage_symm a b ▸ e.edge_subset_regions
  intro w hw
  refine ⟨?_,?_⟩
  · by_cases hC : exteriorCell U z r C
    · exact exteriorCell_region_subset_closure hC (hs hw).1
    · have hD : exteriorCell U z r D := by tauto
      exact exteriorCell_region_subset_closure hD (hs hw).2
  · intro hm
    have hG : w ∈ latticeGraphTrace U :=
      mem_iUnion.mpr ⟨⟨(a,b),ha,hb,hAdj⟩,hw⟩
    have hW : w ∈ latticeOuterFace U z r := interior_subset hm
    exact (JoinedIn.target_mem hW) hG

end PlaneCell

end
end KiwiLean.R404.Triangular
