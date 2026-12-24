import KiwiLean.R398.OuterFaceIncidence

/-! The exact topological frontier is the union of the literal
boundary darts. No unnamed passage from the finite graph to an
embedded outer face is assumed. -/

namespace KiwiLean.R404.Triangular

open Set Relation Filter
open scoped Classical
noncomputable section

namespace PlaneCell

private theorem frontier_vertex_has_dart {U : Set Site} (fU : U.Finite)
    (conn : ConnectedAfterDeletion U) (large : 3 ≤ U.ncard) {q z : Site} {r : ℕ}
    (h : sitePoint q ∈ frontier (latticeOuterFace U z r)) :
    ∃ b : Site, BoundaryDart U z r q b := by
  obtain ⟨C,hC,hCE⟩ := exterior_closure_iff_incident.mp h.1
  obtain ⟨i,hi⟩ := incident_at_vertex hC
  have yes : exteriorCell U z r (star q i) := hi.symm ▸ hCE
  have htrace := frontier_outerFace_subset_trace fU z r h
  obtain ⟨e,he⟩ := mem_iUnion.mp htrace
  have hqe := (sitePoint_mem_edgeImage_iff e.property.2.2).mp he
  have hmem : ∃ b : Site, q ∈ U ∧ b ∈ U ∧ adjacent q b := by
    rcases (show q=e.val.1 ∨ q=e.val.2 by simpa using hqe) with hh|hh
    · exact ⟨e.val.2,hh.symm ▸ e.property.1,e.property.2.1,hh.symm ▸ e.property.2.2⟩
    · exact ⟨e.val.1,hh.symm ▸ e.property.2.1,e.property.1,hh.symm ▸ adjacent_symm e.property.2.2⟩
  obtain ⟨b,hq,hb,hqb⟩ := hmem
  obtain ⟨j,hb'⟩ := starRay_surjective_neighbor hqb
  have notBoth := exterior_at_most_one_of_starRay_present (z := z) (r := r)
    conn large j hq (hb'.symm ▸ hb)
  by_contra hn
  have H (k : Fin 6) : exteriorCell U z r (star q k) ↔ exteriorCell U z r (star q (k+1)) :=
    Classical.not_not.mp (mt (boundary_starRay_iff k).mpr (fun h => hn ⟨_,h⟩))
  have all_eq (k : Fin 6) : exteriorCell U z r (star q k) ↔ exteriorCell U z r (star q 0) := by
    refine Fin.induction (by rfl) (fun k ih => ?_) k
    have hh : k.succ = (k.castSucc : Fin 6)+1 := by
      apply Fin.ext
      change k.val+1 = (k.val+1)%6
      exact (Nat.mod_eq_of_lt k.succ.isLt).symm
    rw [hh]
    exact (H k.castSucc).symm.trans ih
  exact notBoth ⟨(all_eq j).mpr ((all_eq i).mp yes),
    (all_eq (j+1)).mpr ((all_eq i).mp yes)⟩

private theorem openEdge_of_frontier_is_boundary {U : Set Site}
    (conn : ConnectedAfterDeletion U) (large : 3 ≤ U.ncard) {z a b : Site} {r : ℕ}
    (ha : a∈U) (hb : b∈U) (hadj : adjacent a b) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (h : edgePoint a b t ∈ frontier (latticeOuterFace U z r)) : BoundaryDart U z r a b := by
  obtain ⟨C,D,hE⟩ := exists_edgeBetween_of_adjacent hadj
  obtain ⟨R,hR,hr⟩ := exterior_closure_iff_incident.mp h.1
  rcases hE with e|e
  · have hn := e.not_both_exterior (z := z) (r := r) conn large ha hb
    rcases e.only_incident_openEdge ht hR with hR|hR
    · exact e.boundary_iff.mpr (fun h => hn ⟨hR ▸ hr,h.mp (hR ▸ hr)⟩)
    · exact e.boundary_iff.mpr (fun h => hn ⟨h.mpr (hR ▸ hr),hR ▸ hr⟩)
  · have hn := e.not_both_exterior (z := z) (r := r) conn large hb ha
    have hs : edgePoint b a (1-t) = edgePoint a b t := by
      apply Prod.ext <;> simp only [edgePoint] <;> ring
    have hR' : edgePoint b a (1-t) ∈ R.region := hs.symm ▸ hR
    have ht' : 1-t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    apply boundaryDart_symm.mpr
    rcases e.only_incident_openEdge ht' hR' with hR|hR
    · exact e.boundary_iff.mpr (fun h => hn ⟨hR ▸ hr,h.mp (hR ▸ hr)⟩)
    · exact e.boundary_iff.mpr (fun h => hn ⟨h.mpr (hR ▸ hr),hR ▸ hr⟩)

theorem frontier_iff_boundaryDart {U : Set Site} (fU : U.Finite)
    (conn : ConnectedAfterDeletion U) (large : 3 ≤ U.ncard) {x : Plane} {z : Site} {r : ℕ} :
    x ∈ frontier (latticeOuterFace U z r) ↔
      ∃ (a b : Site), BoundaryDart U z r a b ∧ x ∈ edgeImage a b := by
  constructor
  · intro hx
    have hg := frontier_outerFace_subset_trace fU z r hx
    obtain ⟨e,he⟩ := mem_iUnion.mp hg
    obtain ⟨t,ht,rfl⟩ := he
    rcases ht.1.eq_or_lt with h₀|h₀
    · rw [← h₀,edgePoint_zero] at hx ⊢
      obtain ⟨b,hb⟩ := frontier_vertex_has_dart fU conn large hx
      exact ⟨e.val.1,b,hb,⟨0,by norm_num,(edgePoint_zero _ _).symm⟩⟩
    · rcases ht.2.eq_or_lt with h₁|h₁
      · rw [h₁,edgePoint_one] at hx ⊢
        obtain ⟨b,hb⟩ := frontier_vertex_has_dart fU conn large hx
        exact ⟨e.val.2,b,hb,⟨0,by norm_num,(edgePoint_zero _ _).symm⟩⟩
      · exact ⟨e.val.1,e.val.2,openEdge_of_frontier_is_boundary conn large
          e.property.1 e.property.2.1 e.property.2.2 ⟨h₀,h₁⟩ hx,⟨t,ht,rfl⟩⟩
  · rintro ⟨a,b,h,hx⟩
    exact boundaryDart_subset_frontier h hx

theorem boundaryDart_nonempty {U : Set Site} (fU : U.Finite)
    (conn : ConnectedAfterDeletion U) (large : 3 ≤ U.ncard) {z : Site} {r : ℕ}
    (hU : U ⊆ boxAround z r) : ∃ a b : Site, BoundaryDart U z r a b := by
  let a := exteriorAnchor z r
  have ha : a ∉ U := fun h => exteriorAnchor_notMem_box z r (hU h)
  obtain ⟨x,hx⟩ := Set.nonempty_of_ncard_ne_zero (show U.ncard ≠ 0 by omega)
  have hy : ¬ U ⊆ ({x} : Set Site) := by
    intro h
    have H := Set.ncard_le_ncard h (Set.finite_singleton x)
    simp only [Set.ncard_singleton] at H
    omega
  obtain ⟨y,hyU,hyx⟩ := Set.not_subset.mp hy
  obtain ⟨n,v,v0,vn,vStep,vMem⟩ := (conn a x ⟨hx,fun h => ha (h ▸ hx)⟩ y
    ⟨hyU,fun h => ha (h ▸ hyU)⟩).exists_path
  have hn : n ≠ 0 := by
    rintro rfl
    exact hyx (by simpa using vn.symm.trans v0)
  let i : Fin n := ⟨0,Nat.zero_lt_of_ne_zero hn⟩
  let E : latticeGraphEdges U := ⟨(v i.castSucc,v i.succ),(vMem _).1,(vMem _).1,vStep i⟩
  have hG : sitePoint (v i.castSucc) ∈ latticeGraphTrace U :=
    mem_iUnion.mpr ⟨E,⟨0,by norm_num,(edgePoint_zero _ _).symm⟩⟩
  have hO : (latticeOuterFace U z r).Nonempty :=
    ⟨sitePoint a,JoinedIn.refl (fun h => planeBox_compl_subset_latticeOuterFace hU
      (show sitePoint a ∈ (planeBox z r)ᶜ from fun h' => exteriorAnchor_notMem_box z r
        ((sitePoint_mem_planeBox_iff z a r).mp h')) |>.target_mem h)⟩
  have hnFull : latticeOuterFace U z r ≠ univ := by
    intro he
    have hh : sitePoint (v i.castSucc) ∈ latticeOuterFace U z r := by rw [he]; exact mem_univ _
    exact hh.target_mem hG
  have hf : (frontier (latticeOuterFace U z r)).Nonempty := by
    by_contra h
    have he := not_nonempty_iff_eq_empty.mp h
    exact hnFull ((isClopen_iff_frontier_eq_empty.mpr he).eq_univ hO)
  obtain ⟨w,hw⟩ := hf
  obtain ⟨a,b,hab,_⟩ := (frontier_iff_boundaryDart fU conn large).mp hw
  exact ⟨a,b,hab⟩

end PlaneCell

end
end KiwiLean.R404.Triangular
