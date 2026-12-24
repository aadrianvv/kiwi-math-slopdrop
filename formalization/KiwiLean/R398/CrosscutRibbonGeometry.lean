import KiwiLean.R398.OuterFaceIncidence
import KiwiLean.R404.TriangularRepresentativeDisjoint

/-! Literal triangle cells along a strict slab crosscut. A dual move
across a side is allowed whenever that exact primal edge is not a
crosscut dart; chords whose endpoints happen to lie on the crosscut
are handled correctly. -/

namespace KiwiLean.R404.Triangular

open Set Relation Filter
open scoped Classical
noncomputable section

namespace PlaneCell

def inBand (s : ℕ) (C : PlaneCell) : Prop :=
  (s:ℤ) ≤ C.origin.1 ∧ C.origin.1 < 2*(s:ℤ)

theorem region_subset_band {s : ℕ} {C : PlaneCell} (h : inBand s C) :
    C.region ⊆ RectangleCrossing.exteriorBand s := by
  intro z hz
  have b := mem_region_bounds hz
  have lo : (s:ℝ) ≤ C.origin.1 := by exact_mod_cast h.1
  have hi : ((C.origin.1:ℤ):ℝ)+1 ≤ 2*(s:ℝ) := by
    exact_mod_cast (show C.origin.1+1 ≤ 2*(s:ℤ) by have h' := h.2; omega)
  exact ⟨lo.trans b.1,b.2.1.trans hi⟩

theorem EdgeBetween.inBand_of_endpoint_bounds {C D : PlaneCell} {a b : Site}
    (e : EdgeBetween C D a b) {s : ℕ}
    (ha : (s:ℤ) ≤ a.1 ∧ a.1 ≤ 2*(s:ℤ)) (hb : (s:ℤ) ≤ b.1 ∧ b.1 ≤ 2*(s:ℤ))
    (hv : a.1=b.1 → (s:ℤ)<a.1 ∧ a.1<2*(s:ℤ)) : inBand s C ∧ inBand s D := by
  cases e with
  | diagonal a b =>
    change (s:ℤ) ≤ a+1 ∧ a+1 ≤ 2*(s:ℤ) at ha
    change (s:ℤ) ≤ a ∧ a ≤ 2*(s:ℤ) at hb
    dsimp only [inBand,origin]
    exact ⟨⟨hb.1,by omega⟩,⟨hb.1,by omega⟩⟩
  | vertical a b =>
    have h := hv rfl
    change (s:ℤ) < a ∧ a < 2*(s:ℤ) at h
    dsimp only [inBand,origin]
    exact ⟨⟨by omega,h.2⟩,⟨by omega,by omega⟩⟩
  | horizontal a b =>
    change (s:ℤ) ≤ a ∧ a ≤ 2*(s:ℤ) at ha
    change (s:ℤ) ≤ a+1 ∧ a+1 ≤ 2*(s:ℤ) at hb
    dsimp only [inBand,origin]
    exact ⟨⟨ha.1,by omega⟩,⟨ha.1,by omega⟩⟩

end PlaneCell

/-- Two unit lattice edges crossing at a point in the relative
interior of the first edge are identical as unordered edges. -/
theorem open_edge_hit_eq {a b c d : Site} (ab : adjacent a b) (cd : adjacent c d)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h : edgePoint a b t ∈ edgeImage c d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  let w := edgePoint a b t
  have hw : w ∈ edgeImage a b := ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩
  obtain ⟨x,hx,hx'⟩ := adjacent_edge_images_nonempty_implies_common_site ab cd ⟨w,hw,h⟩
  obtain ⟨y,hy,hxy,he,he'⟩ := edgeImage_with_common_source ab hx
  obtain ⟨z,hz,hxz,hf,hf'⟩ := edgeImage_with_common_source cd hx'
  have hyz : y=z := by
    by_contra hn
    have hc : w = sitePoint x := edgeImage_common_source_inter_subset he hf hn
      ⟨he' ▸ hw,hf' ▸ h⟩
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact ht.1.ne' (edgePoint_injective (adjacent_ne ab) (hc.trans (edgePoint_zero _ _).symm))
    · exact ht.2.ne (edgePoint_injective (adjacent_ne ab) (hc.trans (edgePoint_one _ _).symm))
  rw [← hyz] at hz
  simp only [mem_insert_iff,mem_singleton_iff] at hx hx' hy hz
  rcases hx with hx|hx <;> rcases hx' with hx'|hx' <;>
    rcases hy with hy|hy <;> rcases hz with hz|hz <;> grind

namespace RectangleCrossing

open PlaneCell

variable {s : ℕ} (r : RectangleCrossing s)

def PrimalDart (a b : Site) : Prop :=
  ∃ i : Fin (r.length+1), (a=r.path i.castSucc ∧ b=r.path i.succ) ∨
    (b=r.path i.castSucc ∧ a=r.path i.succ)

theorem primalDart_symm {a b : Site} : r.PrimalDart a b ↔ r.PrimalDart b a := by
  simp [PrimalDart,or_comm]

theorem open_edge_off_missing_dart {a b : Site} (ab : adjacent a b) (hn : ¬r.PrimalDart a b)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : edgePoint a b t ∉ r.trace := by
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  have e := open_edge_hit_eq ab (r.edge i) ht hi
  exact hn ⟨i,e.imp id (fun e => ⟨e.2,e.1⟩)⟩

theorem strict_region_avoids_trace (C : PlaneCell) : C.strictRegion ⊆ r.traceᶜ := by
  intro x hx ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  exact PlaneCell.strictRegion_off_edge hx (r.edge i) hi

theorem joined_to_cell {C : PlaneCell} (hB : inBand s C)
    {x : Plane} (hx : x ∈ C.region) (hn : x ∉ r.trace) :
    JoinedIn (exteriorBand s ∩ r.traceᶜ) x C.barycenter := by
  apply JoinedIn.ofLine (continuous_approach C x).continuousOn (approach_zero C x) (approach_one C x)
  rintro _ ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,approach_zero]; exact ⟨region_subset_band hB hx,hn⟩
  · have hh := approach_strict hx h ht.2
    exact ⟨region_subset_band hB (strictRegion_subset_region C hh),r.strict_region_avoids_trace C hh⟩

theorem joined_cells_of_missing_dart {C D : PlaneCell} (hC : inBand s C) (hD : inBand s D)
    {a b : Site} (e : EdgeBetween C D a b) (hn : ¬r.PrimalDart a b) :
    JoinedIn (exteriorBand s ∩ r.traceᶜ) C.barycenter D.barycenter := by
  let x := edgePoint a b (1/2)
  have he := e.edge_subset_regions (show x ∈ edgeImage a b from ⟨1/2,by norm_num,rfl⟩)
  have h := r.open_edge_off_missing_dart e.adjacent hn (show (1/2:ℝ) ∈ Ioo 0 1 by norm_num)
  exact (r.joined_to_cell hC he.1 h).symm.trans (r.joined_to_cell hD he.2 h)

theorem region_subset_closure_upper {C : PlaneCell} (hB : inBand s C)
    (hu : C.barycenter ∈ r.upperPlane) : C.region ⊆ closure r.upperPlane := by
  intro x hx
  have hm : MapsTo (approach C x) (Ioc 0 1) r.upperPlane := fun t ht =>
    let ht' := approach_strict hx ht.1 ht.2
    r.mem_upperPlane_of_joinedIn
      (r.joined_to_cell hB (strictRegion_subset_region C ht') (r.strict_region_avoids_trace C ht')) hu
  have hc : (0:ℝ) ∈ closure (Ioc 0 1) := by rw [closure_Ioc (by norm_num)]; norm_num
  have hh := hm.closure (continuous_approach C x) hc
  rwa [approach_zero] at hh

theorem region_subset_closure_lower {C : PlaneCell} (hB : inBand s C)
    (hl : C.barycenter ∈ r.lowerPlane) : C.region ⊆ closure r.lowerPlane := by
  intro x hx
  have hm : MapsTo (approach C x) (Ioc 0 1) r.lowerPlane := fun t ht =>
    let ht' := approach_strict hx ht.1 ht.2
    r.mem_lowerPlane_of_joinedIn
      (r.joined_to_cell hB (strictRegion_subset_region C ht') (r.strict_region_avoids_trace C ht')) hl
  have hc : (0:ℝ) ∈ closure (Ioc 0 1) := by rw [closure_Ioc (by norm_num)]; norm_num
  have hh := hm.closure (continuous_approach C x) hc
  rwa [approach_zero] at hh

end RectangleCrossing

end
end KiwiLean.R404.Triangular
