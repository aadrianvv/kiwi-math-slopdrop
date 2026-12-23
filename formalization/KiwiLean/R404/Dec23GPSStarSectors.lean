import KiwiLean.R398.CrosscutRibbonGeometry
import KiwiLean.R404.TriangularContourBoxes

/-! Local planar cyclic order at a pivot. If a genuine polygonal lattice
separator distinguishes two open neighbors of the pivot, each intervening
angular sector contains an actual incident edge of that separator. This is
stronger than just finding two closed neighbors or two disjoint arms. -/
noncomputable section
open Set
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open PlaneCell

def incident (C : LatticeCycle) (x y : Site) : Prop := (x,y)∈C.edges ∨ (y,x)∈C.edges

theorem off_missing {C : LatticeCycle} {x y : Site} (xy : adjacent x y) (miss : ¬incident C x y)
    {t : ℝ} (ht : t∈Ioo 0 1) : edgePoint x y t ∉ C.trace := by
  intro h;obtain ⟨e,he⟩ := mem_iUnion.mp h
  rcases open_edge_hit_eq xy (C.adjacent_of_mem_edges e.property) ht he with ⟨a,b⟩|⟨a,b⟩
  · apply miss;left;rw [a,b];exact e.property
  · apply miss;right;rw [b,a];exact e.property

theorem face_join (C : LatticeCycle) (S : PlaneCell) {z : Plane} (hz : z∈S.region) (off : z∉C.trace) :
    JoinedIn C.traceᶜ z S.barycenter := by
  apply JoinedIn.ofLine (continuous_approach S z).continuousOn (approach_zero S z) (approach_one S z)
  rintro _ ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with h|h
  · rw [←h,approach_zero];exact off
  · intro hm;obtain ⟨e,he⟩ := mem_iUnion.mp hm
    exact strictRegion_off_edge (approach_strict hz h ht.2) (C.adjacent_of_mem_edges e.property) he

theorem both_sectors {x : Site} {j : Fin 6} {z : Plane} (hz : z∈edgeImage x (starRay x j)) :
    z∈(star x j).region ∩ (star x (j+1)).region := by
  rcases star_side_cases x j with e|e|e|e
  · exact e.edge_subset_regions hz
  · exact (e.edge_subset_regions hz).symm
  · exact e.edge_subset_regions (edgeImage_symm _ _ ▸ hz)
  · exact (e.edge_subset_regions (edgeImage_symm _ _ ▸ hz)).symm

theorem missing_link {x : Site} {j : Fin 6} (C : LatticeCycle) (miss : ¬incident C x (starRay x j)) :
    JoinedIn C.traceᶜ (star x j).barycenter (star x (j+1)).barycenter := by
  let z := edgePoint x (starRay x j) (1/2)
  have both := both_sectors (x:=x) (j:=j) (show z∈edgeImage x (starRay x j) from ⟨1/2,by norm_num,rfl⟩)
  have off : z ∉ C.trace := off_missing (adjacent_starRay x j) miss (by norm_num)
  exact (face_join C _ both.1 off).symm.trans (face_join C _ both.2 off)

theorem incoming_links {x : Site} {j : Fin 6} (C : LatticeCycle) (hn : starRay x j∉C.vertices) :
    JoinedIn C.traceᶜ (sitePoint (starRay x j)) (star x j).barycenter ∧
    JoinedIn C.traceᶜ (sitePoint (starRay x j)) (star x (j+1)).barycenter := by
  have both := both_sectors (x:=x) (j:=j) (show sitePoint (starRay x j)∈edgeImage x (starRay x j) from
    ⟨1,by norm_num,(edgePoint_one _ _).symm⟩)
  have off := fun memT => hn ((sitePoint_mem_trace_iff_vertices C _).mp memT)
  exact ⟨face_join C _ both.1 off,face_join C _ both.2 off⟩

def cyclicBetween (a j b : Fin 6) : Prop := if a<b then a<j ∧ j<b else a<j ∨ j<b

private theorem change_step (A : ℕ→Prop) {s t : ℕ} (st : s≤t) (h : ¬(A s ↔ A t)) :
    ∃ n,s≤n ∧ n<t ∧ ¬(A n ↔ A (n+1)) := by
  induction t,st using Nat.le_induction with
  | base => exact (h Iff.rfl).elim
  | succ k sk ih =>
    by_cases Q : A k ↔ A (k+1)
    · obtain ⟨n,lo,hi,nn⟩ := ih (fun q => h (q.trans Q));exact ⟨n,lo,by omega,nn⟩
    · exact ⟨k,sk,Nat.lt_succ_self _,Q⟩

theorem change_cyclic (A : Fin 6→Prop) (a b : Fin 6) (ne : a≠b) (h : ¬(A (a+1) ↔ A b)) :
    ∃ j,cyclicBetween a j b ∧ ¬(A j ↔ A (j+1)) := by
  let t := if a<b then b.val else b.val+6
  have an := a.isLt;have bn := b.isLt
  have hn : a.val ≠ b.val := fun e => ne (Fin.ext e)
  let cast (n : ℕ) : Fin 6 := ⟨n%6,Nat.mod_lt _ (by decide)⟩
  have next (n : ℕ) : cast (n+1)=cast n+1 := Fin.ext (by change (n+1)%6=(n%6+1)%6;omega)
  have st : a.val+1≤t := by
    dsimp [t];split_ifs with q
    · exact q
    · omega
  have A0 : cast a.val=a := Fin.ext (Nat.mod_eq_of_lt an)
  have B0 : cast t=b := by
    apply Fin.ext;change t%6=b.val;dsimp [t];split <;> omega
  obtain ⟨n,lo,hi,sw⟩ := change_step (fun n : ℕ => A (cast n)) st (by simpa only [next,A0,B0] using h)
  refine ⟨cast n,?_,by simpa only [next] using sw⟩
  dsimp only [t] at hi
  unfold cyclicBetween
  split_ifs at hi ⊢ with q
  · change a.val<n%6 ∧ n%6<b.val;omega
  · change a.val<n%6 ∨ n%6<b.val;omega

theorem actual_star_sectors {x : Site} (C : LatticeCycle) (a b : Fin 6)
    (oa : starRay x a∉C.vertices) (ob : starRay x b∉C.vertices)
    (diff : starRay x b∉C.inside (starRay x a)) :
    ∃ j k : Fin 6,cyclicBetween a j b ∧ cyclicBetween b k a ∧
      incident C x (starRay x j) ∧ incident C x (starRay x k) := by
  let A (q : Fin 6) := JoinedIn C.traceᶜ (sitePoint (starRay x a)) (star x q).barycenter
  have ha := incoming_links C oa
  have hb := incoming_links C ob
  have b0 : ¬A b := fun u => diff (u.trans hb.1.symm)
  have b1 : ¬A (b+1) := fun u => diff (u.trans hb.2.symm)
  have ne : a≠b := fun eq => b0 (eq ▸ ha.1)
  have dart (q : Fin 6) (h : ¬(A q↔A (q+1))) : incident C x (starRay x q) := by
    by_contra miss
    have H := missing_link C miss
    exact h ⟨fun z => z.trans H,fun z => z.trans H.symm⟩
  obtain ⟨j,hj,Hj⟩ := change_cyclic A a b ne (fun q => b0 (q.mp ha.2))
  obtain ⟨k,hk,Hk⟩ := change_cyclic A b a ne.symm (fun q => b1 (q.mpr ha.1))
  exact ⟨j,k,hj,hk,dart j Hj,dart k Hk⟩

#print axioms actual_star_sectors
end KiwiLean.R404.Triangular.GPSLocal
