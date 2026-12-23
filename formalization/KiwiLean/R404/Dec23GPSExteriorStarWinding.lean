import KiwiLean.R404.Dec23GPSStarSectors
import KiwiLean.R398.OuterFaceNonbridge
import KiwiLean.R404.TriangularOuterFaceBridge
import KiwiLean.R404.TriangularRectangleWalkDrawing

/-! Two actually traversed exterior sectors prohibit crossed connections in a punctured lattice star. -/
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

#print axioms exterior_no_path
end KiwiLean.R404.Triangular.GPSLocal
