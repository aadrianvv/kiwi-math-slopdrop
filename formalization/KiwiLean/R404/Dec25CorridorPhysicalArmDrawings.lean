import KiwiLean.R404.Dec25CorridorHexFaceArms
import KiwiLean.R404.Dec23TwoColorDrawings

/-! Four positive-width disjoint physical witnesses, all on the original
two-color sample. The closed tiles on opposite sides of a color
interface need not be disjoint; this is a statement about four actual
compact polygonal centerlines carried by those tiles. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter Metric GPSQuad Clock
open scoped Topology Classical

theorem finite_path_tubes {E I:Type*} [MetricSpace E] [Finite I]
    (Z:I→Set E)(cp:∀i,IsCompact (Z i))(off:Pairwise (fun i j=>Disjoint (Z i) (Z j))):
    ∃δ:ℝ,0<δ ∧ Pairwise (fun i j=>Disjoint (cthickening δ (Z i)) (cthickening δ (Z j))):=by
  have sm (i j:I):∀ᶠ δ in 𝓝[>] (0:ℝ), i≠j→Disjoint (cthickening δ (Z i)) (cthickening δ (Z j)):=by
    by_cases same:i=j
    · exact Eventually.of_forall (fun _ n=>(n same).elim)
    obtain ⟨d,pos,sep⟩:=(off same).exists_cthickenings (cp i) (cp j).isClosed
    filter_upwards [(eventually_lt_nhds pos).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)] with δ h _
    exact sep.mono (cthickening_mono h.le _) (cthickening_mono h.le _)
  have every:∀ᶠ δ in 𝓝[>] (0:ℝ), ∀i j:I,i≠j→Disjoint (cthickening δ (Z i)) (cthickening δ (Z j)):=
    Filter.eventually_all.mpr fun i=>Filter.eventually_all.mpr (sm i)
  have positive : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have combined : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧ ∀i j:I,i≠j→Disjoint (cthickening δ (Z i)) (cthickening δ (Z j)) := positive.and every
  obtain ⟨δ,p,h⟩:=combined.exists
  exact ⟨δ,p,fun i j ne=>h i j ne⟩

theorem contact_drawings {R:ℝ}(rp:0<R){s:ℕ}{O:Set Site}{u:Config}(A:ContactArms s O u):
    ∃P:∀i:Fin 4,Path (scaled R (A.start i)) (scaled R (A.stop i)),
      (∀i t,∃z∈(A.path i).support,P i t∈tile R z ∧ z∈O ∧ z∉boxAround 0 s ∧ u z=parityColor A.phase i) ∧
      ∃δ:ℝ,0<δ ∧ Pairwise (fun i j=>Disjoint (cthickening δ (range (P i))) (cthickening δ (range (P j)))):=by
  let V:=fun i=>{z:Site|z∈(A.path i).support}
  have make (i:Fin 4):∃P:Path (scaled R (A.start i)) (scaled R (A.stop i)),∀t,P t∈drawRoom R (V i):=by
    obtain ⟨p,hp⟩:=(path_on_support (A.path i)).joinedIn_drawing
    rw [←drawMap_site R (A.start i),←drawMap_site R (A.stop i)]
    exact ⟨p.map (drawMap_continuous R),fun t=>mem_image_of_mem _ (hp t)⟩
  choose P hP using make
  refine ⟨P,?_,?_⟩
  · intro i t
    obtain ⟨v,hv,inTile⟩:=mem_iUnion₂.mp (drawing_in_tiles rp _ (hP i t))
    exact ⟨v,hv,inTile,A.covered i v hv⟩
  apply finite_path_tubes _ (fun i=>isCompact_range (P i).continuous)
  intro i j ij
  exact (drawn_disjoint rp (A.apart ij)).mono (range_subset_iff.mpr (hP i)) (range_subset_iff.mpr (hP j))

#print axioms finite_path_tubes
#print axioms contact_drawings
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end


