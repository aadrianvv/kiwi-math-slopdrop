import KiwiLean.R398.OuterFaceWalk

/-! Any one cycle component of the degree-two exterior boundary
already contains every boundary dart. A primal walk leaving that
cycle enters its nonexterior winding sector and cannot recover the
exterior winding except by returning to the cycle. -/

namespace KiwiLean.R404.Triangular

open Set Relation Filter SimpleGraph
open scoped Classical
noncomputable section

namespace PlaneCell

variable {U : Set Site} {z : Site} {r : ℕ} {u : U}

def exteriorValue (L : DartLoop) (z : Site) (r : ℕ) : ℤ :=
  planarWinding L (sitePoint (exteriorAnchor z r))

theorem winding_eq_exteriorValue {L : DartLoop} (hL : ∀ i, L.vertex i∈U)
    {C : PlaneCell} (h : exteriorCell U z r C) : winding L C = exteriorValue L z r := by
  have hp := JoinedIn.mono h (Set.compl_subset_compl.mpr (L.trace_subset_graphTrace hL))
  have hs := planarWinding_eq_of_joined hp
  rw [planarWinding_eq_on_cell hp.target_mem (strictRegion_subset_region C (barycenter_strict C))] at hs
  exact hs.symm

private theorem same_status_winding_of_le {p : (boundaryGraph U z r).Walk u u}
    (conn : ConnectedAfterDeletion U) (q : Site) {i j : Fin 6} (hij : i ≤ j)
    (h : exteriorCell U z r (star q i) ↔ exteriorCell U z r (star q j)) :
    winding (boundaryDartLoop p) (star q i) = winding (boundaryDartLoop p) (star q j) := by
  let L := boundaryDartLoop p
  let flux (k : ℕ) : ℤ := L.flux q (starRay q (idx k))
  have he : exteriorBits U z r q i = exteriorBits U z r q j := decide_eq_decide.mpr h
  have hinterval := exterior_cyclic_interval conn z r q i j hij he
  have hz (k : ℕ) (h : idx k ∉ switches (exteriorBits U z r q)) : flux k = 0 :=
    loop_flux_zero_if_not_boundary p (fun h₀ => h ((mem_exterior_switches (idx k)).mpr h₀))
  have hf (k : ℕ) (h : k < 6) : (idx k).val=k := Nat.mod_eq_of_lt h
  have hW := interval_winding L q (show i.val ≤ j.val from hij)
  change winding L (star q (idx j.val)) - winding L (star q (idx i.val)) = -∑ k ∈ Finset.Ico i.val j.val, flux k at hW
  rw [idx_val,idx_val] at hW
  rcases hinterval with hd|hd
  · have hs : ∑ k ∈ Finset.Ico i.val j.val, flux k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hk
      have hh := hf k (h₂.trans j.isLt)
      apply hz
      exact hd (idx k) (by change i.val ≤ (idx k).val ∧ (idx k).val < j.val; rw [hh]; exact ⟨h₁,h₂⟩)
    rw [hs,neg_zero] at hW
    linarith
  · have total : ∑ k ∈ Finset.Ico (0:ℕ) 6, flux k = 0 := by
      have H := interval_winding L q (show 0 ≤ (6:ℕ) from by decide)
      change winding L (star q (idx 6)) - winding L (star q (idx 0)) = -∑ k ∈ Finset.Ico (0:ℕ) 6, flux k at H
      have ee : idx 6 = idx 0 := rfl
      rw [ee,sub_self] at H
      linarith
    have low : (∑ k ∈ Finset.Ico (0:ℕ) i.val, flux k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hl := (Finset.mem_Ico.mp hk).2
      have hh := hf k (hl.trans i.isLt)
      apply hz
      exact hd (idx k) (by change ¬(i.val ≤ (idx k).val ∧ (idx k).val < j.val); rw [hh]; omega)
    have high : (∑ k ∈ Finset.Ico j.val 6, flux k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk
      have hh := hf k hu
      apply hz
      exact hd (idx k) (by change ¬(i.val ≤ (idx k).val ∧ (idx k).val < j.val); rw [hh]; omega)
    have hsplit := Finset.sum_Ico_consecutive flux (Nat.zero_le i.val) (show i.val ≤ j.val from hij)
    have hsplit' := Finset.sum_Ico_consecutive flux (Nat.zero_le j.val) j.isLt.le
    linarith

theorem same_status_winding {p : (boundaryGraph U z r).Walk u u}
    (conn : ConnectedAfterDeletion U) (q : Site) {i j : Fin 6}
    (h : exteriorCell U z r (star q i) ↔ exteriorCell U z r (star q j)) :
    winding (boundaryDartLoop p) (star q i) = winding (boundaryDartLoop p) (star q j) := by
  rcases le_total i j with hij|hji
  · exact same_status_winding_of_le conn q hij h
  · exact (same_status_winding_of_le conn q hji h.symm).symm

theorem nonexterior_star_winding {p : (boundaryGraph U z r).Walk u u} (pc : p.IsCycle)
    (fU : U.Finite) (conn : ConnectedAfterDeletion U) {q : Site} (hq : onBoundaryWalk p q)
    {i : Fin 6} (hi : ¬exteriorCell U z r (star q i)) :
    winding (boundaryDartLoop p) (star q i) ≠ exteriorValue (boundaryDartLoop p) z r := by
  obtain ⟨a,ha⟩ := exists_boundary_edge_at_onWalk pc hq
  have ⟨qU,aU,hqa⟩ := boundaryDart_present ha
  obtain ⟨j,hj⟩ := starRay_surjective_neighbor hqa
  have hb : BoundaryDart U z r q (starRay q j) := hj.symm ▸ ha
  have hsplit := (boundary_starRay_iff j).mp hb
  have hqS : (⟨q,qU⟩ : U) ∈ p.support := by
    obtain ⟨v,hv,he⟩ := hq
    exact (Subtype.ext he : v = ⟨q,qU⟩) ▸ hv
  have he := cycle_edge_of_boundary_at_mem (b := ⟨a,aU⟩) pc fU conn hqS ha
  have hn := loop_flux_ne_zero_of_cycle_edge pc he
  have hjump := winding_jump_star (boundaryDartLoop p) q j
  rw [hj] at hjump
  by_cases h₁ : exteriorCell U z r (star q j)
  · have h₂ : ¬ exteriorCell U z r (star q (j+1)) := fun h₂ => hsplit ⟨fun _ => h₂,fun _ => h₁⟩
    have eq := same_status_winding (p := p) conn q (i := i) (j := j+1) (by tauto)
    rw [eq,← winding_eq_exteriorValue (boundaryDartLoop_in_U p) h₁]
    intro h
    exact hn (by linarith)
  · have h₂ : exteriorCell U z r (star q (j+1)) := by tauto
    have eq := same_status_winding (p := p) conn q (i := i) (j := j) (by tauto)
    rw [eq,← winding_eq_exteriorValue (boundaryDartLoop_in_U p) h₂]
    intro h
    exact hn (by linarith)

theorem outgoing_edge_winding_off {p : (boundaryGraph U z r).Walk u u} (pc : p.IsCycle)
    (fU : U.Finite) (conn : ConnectedAfterDeletion U) (large : 3 ≤ U.ncard)
    {a b : Site} (ha : onBoundaryWalk p a) (hb : ¬onBoundaryWalk p b) (hbU : b∈U)
    (adj : adjacent a b) :
    planarWinding (boundaryDartLoop p) (sitePoint b) ≠ exteriorValue (boundaryDartLoop p) z r := by
  obtain ⟨i,hi⟩ := starRay_surjective_neighbor adj
  have haU : a∈U := by obtain ⟨x,_,rfl⟩ := ha; exact x.property
  have hn : ¬ BoundaryDart U z r a (starRay a i) := by
    intro h
    exact hb (hi ▸ onBoundaryWalk_of_boundary pc fU conn ha h)
  have heq : exteriorCell U z r (star a i) ↔ exteriorCell U z r (star a (i+1)) :=
    Classical.not_not.mp (mt (boundary_starRay_iff i).mpr hn)
  have hnot := exterior_at_most_one_of_starRay_present (z := z) (r := r)
    conn large i haU (hi.symm ▸ hbU)
  have hnE : ¬ exteriorCell U z r (star a i) := fun h => hnot ⟨h,heq.mp h⟩
  have hw : sitePoint b ∈ (star a i).region := by
    have hit (x y : Site) : sitePoint y ∈ edgeImage x y := ⟨1,by norm_num,(edgePoint_one x y).symm⟩
    have hit' (x y : Site) : sitePoint x ∈ edgeImage x y := ⟨0,by norm_num,(edgePoint_zero x y).symm⟩
    rw [← hi]
    rcases star_side_cases a i with e|e|e|e
    · exact (e.edge_subset_regions (hit _ _)).1
    · exact (e.edge_subset_regions (hit _ _)).2
    · exact (e.edge_subset_regions (hit' _ _)).1
    · exact (e.edge_subset_regions (hit' _ _)).2
  rw [planarWinding_eq_on_cell (fun h => hb (loop_trace_vertex_onWalk h)) hw]
  exact nonexterior_star_winding pc fU conn ha hnE

theorem winding_off_of_walk {p : (boundaryGraph U z r).Walk u u} (pc : p.IsCycle)
    (fU : U.Finite) (conn : ConnectedAfterDeletion U) (large : 3 ≤ U.ncard)
    {a b : Site} (ha : onBoundaryWalk p a) (w : Walk U a b) :
    ¬onBoundaryWalk p b →
      planarWinding (boundaryDartLoop p) (sitePoint b) ≠ exteriorValue (boundaryDartLoop p) z r := by
  obtain ⟨_,w'⟩ := w
  induction w' with
  | refl => exact fun h => (h ha).elim
  | tail hStep e ih =>
    rename_i c d
    intro hd
    by_cases hc : onBoundaryWalk p c
    · exact outgoing_edge_winding_off pc fU conn large hc hd e.2 e.1
    · rw [← equal_winding_along_noncycle_edge e.1 hc hd]
      exact ih hc

theorem every_boundaryDart_on_cycle {p : (boundaryGraph U z r).Walk u u} (pc : p.IsCycle)
    (fU : U.Finite) (conn : ConnectedAfterDeletion U) (large : 3 ≤ U.ncard)
    (hBox : U ⊆ boxAround z r) {a b : Site} (h : BoundaryDart U z r a b) :
    ∃ (x y : U), x.val=a ∧ y.val=b ∧ p.toSubgraph.Adj x y := by
  obtain ⟨ha,hb,_⟩ := boundaryDart_present h
  have hA : onBoundaryWalk p a := by
    by_contra hn
    let x := exteriorAnchor z r
    have hux : x ∉ U := fun h => exteriorAnchor_notMem_box z r (hBox h)
    have ww : Walk U u.val a := (conn x u.val ⟨u.property,fun h => hux (h ▸ u.property)⟩
      a ⟨ha,fun h => hux (h ▸ ha)⟩).mono sdiff_subset
    have H := winding_off_of_walk pc fU conn large ⟨u,p.start_mem_support,rfl⟩ ww hn
    obtain ⟨C,D,hE,hD⟩ := h
    have hs : sitePoint a ∈ C.region ∩ D.region := by
      rcases hE with e|e
      · exact e.edge_subset_regions ⟨0,by norm_num,(edgePoint_zero _ _).symm⟩
      · exact e.edge_subset_regions ⟨1,by norm_num,(edgePoint_one _ _).symm⟩
    have hh : sitePoint a ∉ (boundaryDartLoop p).trace := fun h => hn (loop_trace_vertex_onWalk h)
    by_cases hC : exteriorCell U z r C
    · exact H ((planarWinding_eq_on_cell hh hs.1).trans
        (winding_eq_exteriorValue (boundaryDartLoop_in_U p) hC))
    · have hD' : exteriorCell U z r D := by tauto
      exact H ((planarWinding_eq_on_cell hh hs.2).trans
        (winding_eq_exteriorValue (boundaryDartLoop_in_U p) hD'))
  have hAS : (⟨a,ha⟩ : U) ∈ p.support := by
    obtain ⟨q,hq,he⟩ := hA
    exact (Subtype.ext he : q = ⟨a,ha⟩) ▸ hq
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,rfl,rfl,cycle_edge_of_boundary_at_mem pc fU conn hAS h⟩

end PlaneCell

end
end KiwiLean.R404.Triangular
