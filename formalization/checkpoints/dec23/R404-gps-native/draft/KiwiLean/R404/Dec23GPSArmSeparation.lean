import KiwiLean.R404.Dec23GPSProtectedPhysicalArms
import KiwiLean.R404.TriangularRectangleWalkDrawing

/-! The two same-color rays of alternating single-hex arms are in distinct
monochromatic clusters of the entire punctured box. Two opposing rays reach
its boundary and so have access to the actual exterior face. A connecting
path for the same-color pair would form a two-spoke closed walk whose integer
winding separates these two exterior sectors. No continuum Jordan axiom. -/
noncomputable section
open Real Set Function
open scoped BigOperators
namespace KiwiLean.R404.Triangular.GPSLocal
open PlaneCell

private theorem drawing_contains_trace (V : Set Site) : latticeGraphTrace V⊆rectangularWalkDrawing V := by
  intro z hz
  obtain ⟨e,he⟩:=mem_iUnion.mp hz
  exact Or.inr (mem_iUnion.mpr ⟨⟨e.val,e.prop.2.2,e.prop.1,e.prop.2.1⟩,he⟩)

theorem shell_exit (z : Site) (t : ℕ) (far : latticeDist 0 z=t) :
    ∃y, adjacent z y ∧ y∉boxAround 0 t := by
  obtain ⟨a,b⟩:=z
  simp only [latticeDist,sub_zero,siteRadius] at far
  by_cases side : b.natAbs≤a.natAbs
  · rw [max_eq_left side] at far
    cases a with
    | ofNat n =>
      refine ⟨((n+1:ℕ),b),Or.inl ⟨by simp,rfl⟩,?_⟩
      change n=t at far
      change ¬latticeDist 0 ((n+1:ℕ),b)≤t
      rw [latticeDist,sub_zero]
      change ¬max (n+1) b.natAbs≤t
      omega
    | negSucc n =>
      refine ⟨(Int.negSucc (n+1),b),Or.inl ⟨by simp [Int.negSucc_eq],rfl⟩,?_⟩
      simp only [boxAround,mem_ofPred_eq,latticeDist,sub_zero,siteRadius,max_le_iff,Int.natAbs_negSucc] at *
      omega
  · rw [max_eq_right (le_of_not_ge side)] at far
    cases b with
    | ofNat n =>
      refine ⟨(a,(n+1:ℕ)),Or.inr (Or.inl ⟨rfl,by simp⟩),?_⟩
      change n=t at far
      change ¬latticeDist 0 (a,(n+1:ℕ))≤t
      rw [latticeDist,sub_zero]
      change ¬max a.natAbs (n+1)≤t
      omega
    | negSucc n =>
      refine ⟨(a,Int.negSucc (n+1)),Or.inr (Or.inl ⟨rfl,by simp [Int.negSucc_eq]⟩),?_⟩
      simp only [boxAround,mem_ofPred_eq,latticeDist,sub_zero,siteRadius,max_le_iff,Int.natAbs_negSucc] at *
      omega

theorem exit_ray_exterior {t : ℕ} {V : Set Site} (room : V⊆boxAround 0 t) {i : Fin 6}
    {y : Site} (far : latticeDist 0 y=t) (go : Walk Vᶜ (starRay 0 i) y) :
    exteriorCell V 0 t (star 0 i) := by
  obtain ⟨z,adj,out⟩:=shell_exit y t far
  have ww : Walk Vᶜ (starRay 0 i) z := go.tail adj (fun h => out (room h))
  have sub : rectangularWalkDrawing Vᶜ ⊆ (latticeGraphTrace V)ᶜ := fun _ h htr =>
    disjoint_left.mp (rectangularWalkDrawing_disjoint disjoint_compl_left) h (drawing_contains_trace _ htr)
  have joined := ww.joinedIn_drawing.mono sub
  have extZ := planeBox_compl_subset_latticeOuterFace room (show sitePoint z∉planeBox 0 t from
    fun h => out ((sitePoint_mem_planeBox_iff _ _ _).mp h))
  apply exteriorCell_of_region _ (extZ.trans joined.symm)
  exact (both_sectors (x:=0) (j:=i) (show sitePoint (starRay 0 i)∈edgeImage 0 (starRay 0 i) from
    ⟨1,by norm_num,(edgePoint_one _ _).symm⟩)).1

/-- Only need the actual one path between two specified neighbors; no global
biconnectivity condition on the (possibly very disconnected) colored set. -/
theorem exterior_no_path {U : Set Site} {z q : Site} {r : ℕ} (hq : q∈U) {i j s t : Fin 6}
    (hij : i≤j) (hi : exteriorCell U z r (star q i)) (hj : exteriorCell U z r (star q j))
    (hs : i≤s ∧ s<j) (ht : ¬(i≤t ∧ t<j)) :
    ¬Walk (U \ {q}) (starRay q s) (starRay q t) := by
  classical
  intro path
  obtain ⟨L,hL,hF⟩:=DartLoop.of_path_around_star (adjacent_starRay _ _) (adjacent_starRay _ _) hq path
  have he : JoinedIn (latticeGraphTrace U)ᶜ (star q i).barycenter (star q j).barycenter :=
    hi.symm.trans hj
  have hf := he.mono (compl_subset_compl.mpr (L.trace_subset_graphTrace hL))
  have hw := planarWinding_eq_of_joined hf
  rw [planarWinding_eq_on_cell hf.source_mem (strictRegion_subset_region _ (barycenter_strict _)),
    planarWinding_eq_on_cell hf.target_mem (strictRegion_subset_region _ (barycenter_strict _))] at hw
  have hsI : s.val ∈ Finset.Ico i.val j.val := Finset.mem_Ico.mpr hs
  have htI : t.val ∉ Finset.Ico i.val j.val := fun h => ht (show i.val ≤ t.val ∧ t.val < j.val from Finset.mem_Ico.mp h)
  have H (k : ℕ) (hk : k ∈ Finset.Ico i.val j.val) (v : Fin 6) :
      starRay q (idx k) = starRay q v ↔ k = v.val := by
    have hlt : k < 6 := (Finset.mem_Ico.mp hk).2.trans j.isLt
    constructor
    · intro he'
      simpa [idx,Nat.mod_eq_of_lt hlt] using congrArg Fin.val (starRay_injective q he')
    · rintro rfl
      rw [idx_val]
  have sumS : ∑ k ∈ Finset.Ico i.val j.val, DartLoop.mark (starRay q (idx k) = starRay q s) = 1 := by
    rw [Finset.sum_eq_single s.val]
    · simp [idx_val,DartLoop.mark]
    · intro k hk hks
      simp [DartLoop.mark,H k hk s,hks]
    · intro hn; exact (hn hsI).elim
  have sumT : ∑ k ∈ Finset.Ico i.val j.val, DartLoop.mark (starRay q (idx k) = starRay q t) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have ne : k ≠ t.val := fun h => htI (h ▸ hk)
    simp [DartLoop.mark,H k hk t,ne]
  have hW := interval_winding L q (show i.val ≤ j.val from hij)
  simp_rw [idx_val,hF,Finset.sum_sub_distrib,sumS,sumT] at hW
  omega

def bundleDir (d : Fin 4→Fin 6) (n : Fin 4) := d n+5

private def windows (d : Fin 4→Fin 6) (n m j k : Fin 4) : Prop :=
  bundleDir d j≤bundleDir d k ∧
  (((bundleDir d j≤bundleDir d n ∧ bundleDir d n<bundleDir d k) ∧ ¬(bundleDir d j≤bundleDir d m ∧ bundleDir d m<bundleDir d k)) ∨
    ((bundleDir d j≤bundleDir d m ∧ bundleDir d m<bundleDir d k) ∧ ¬(bundleDir d j≤bundleDir d n ∧ bundleDir d n<bundleDir d k)))

private instance decWindows (d : Fin 4→Fin 6) (n m j k : Fin 4) : Decidable (windows d n m j k) := by
  unfold windows;infer_instance

private def otherPair (d : Fin 4→Fin 6) (col : Bool) (n m j k : Fin 4) : Prop :=
  Clock.parityColor col j≠Clock.parityColor col n ∧ Clock.parityColor col k≠Clock.parityColor col n ∧
  windows d n m j k
private instance decOtherPair (d : Fin 4→Fin 6) (col : Bool) (n m j k : Fin 4) :
    Decidable (otherPair d col n m j k) := by unfold otherPair;infer_instance
private def findPair (d : Fin 4→Fin 6) (col : Bool) (n m : Fin 4) : Prop :=
  n≠m → Clock.parityColor col n=Clock.parityColor col m → ∃j k : Fin 4,otherPair d col n m j k
private instance decFindPair (d : Fin 4→Fin 6) (col : Bool) (n m : Fin 4) :
    Decidable (findPair d col n m) := by unfold findPair;infer_instance
private def allPairs (d : Fin 4→Fin 6) (col : Bool) : Prop := ∀n m : Fin 4,findPair d col n m
private instance decAllPairs (d : Fin 4→Fin 6) (col : Bool) : Decidable (allPairs d col) := by
  unfold allPairs;infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
private theorem choose_complement : ∀a b c d : Fin 6,a<b→b<c→c<d→
    allPairs ![a,b,c,d] false ∧ allPairs ![a,b,c,d] true := by decide

private theorem found (d : Fin 4→Fin 6) (ord : StrictMono d) {col : Bool} {n m : Fin 4}
    (ne : n≠m) (same : Clock.parityColor col n=Clock.parityColor col m) :
    ∃j k : Fin 4,Clock.parityColor col j≠Clock.parityColor col n ∧ Clock.parityColor col k≠Clock.parityColor col n ∧
      windows d n m j k := by
  have eq : ![d 0,d 1,d 2,d 3]=d := by funext l;fin_cases l <;> simp
  have H :=choose_complement (d 0) (d 1) (d 2) (d 3) (ord (by decide)) (ord (by decide)) (ord (by decide))
  rw [eq] at H
  cases col
  · exact H.1 n m ne same
  · exact H.2 n m ne same

theorem opposite_clusters {w : Config} {t : ℕ} (A : Clock.Threads w {z | latticeDist 0 z=t})
    {n m : Fin 4} (nm : n≠m) (same : Clock.parityColor A.first n=Clock.parityColor A.first m) :
    ¬Walk {u | u∈boxAround 0 t ∧ u≠0 ∧ w u=Clock.parityColor A.first n}
      (Clock.neighbor (A.direction n)) (Clock.neighbor (A.direction m)) := by
  intro walk
  let V := insert (0:Site) {u | u∈boxAround 0 t ∧ w u=Clock.parityColor A.first n}
  have room : V⊆boxAround 0 t := by
    rintro u (hub|⟨h,_⟩)
    · rw [hub];simp [boxAround,latticeDist_self]
    · exact h
  have coord (l : Fin 4) : Clock.neighbor (A.direction l)=starRay 0 (bundleDir A.direction l) := by
    have H := clock_to_star 0 (bundleDir A.direction l)
    rw [zero_add,show bundleDir A.direction l+1=A.direction l by unfold bundleDir;omega] at H
    exact H
  have trip (j : Fin 4) (other : Clock.parityColor A.first j≠Clock.parityColor A.first n) :
      exteriorCell V 0 t (star 0 (bundleDir A.direction j)) := by
    obtain ⟨y,far,path⟩:=A.reaches j
    apply exit_ray_exterior room far
    rw [←coord]
    refine Walk.mono (V:=Vᶜ) ?_ path
    intro u hu
    change u∉V
    intro hV
    obtain ⟨neq,col⟩:=A.colored j u hu
    rcases hV with e|⟨_,e⟩
    · exact neq e
    · exact other (col.symm.trans e)
  have base : (0:Site)∈V := mem_insert _ _
  have P : Walk (V \ {0}) (starRay 0 (bundleDir A.direction n)) (starRay 0 (bundleDir A.direction m)) := by
    rw [←coord,←coord]
    refine Walk.mono (V:=V \ {0}) ?_ walk
    intro z h
    exact ⟨Or.inr ⟨h.1,h.2.2⟩,h.2.1⟩
  obtain ⟨j,k,cj,ck,order,cases⟩:=found A.direction A.ordered nm same
  rcases cases with H|H
  · exact exterior_no_path base order (trip _ cj) (trip _ ck) H.1 H.2 P
  · exact exterior_no_path base order (trip _ cj) (trip _ ck) H.1 H.2 P.symm
#print axioms opposite_clusters
end KiwiLean.R404.Triangular.GPSLocal
