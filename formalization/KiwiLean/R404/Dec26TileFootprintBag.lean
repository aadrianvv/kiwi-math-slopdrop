import KiwiLean.R404.Dec26TileSelectedComponents

/-! Pair each tile-selected component with the centres of exactly the
same occupied sites. This bound holds even if the cutoff has an atom.
Unlike a diameter-threshold stability claim it loses NO components. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead.CCKRoom
open Set Metric TopologicalSpace
open scoped ENNReal Classical
variable {E:Type*} [MetricSpace E]

def footPiece (T:Site→Set E)(W:Set Site)(fw:W.Finite)(compact:∀i,IsCompact (T i))(non:∀i,(T i).Nonempty)
    {d:ℝ}(x:{i//tileSelected T W d i}):NonemptyCompacts E:=
  ⟨⟨footprint T W x.val,(finite_component fw x.val).isCompact_biUnion (fun i _=>compact i)⟩,
    let ⟨z,hz⟩:=non x.val
    ⟨z,mem_iUnion₂.mpr ⟨x.val,Walk.refl x.property.1,hz⟩⟩⟩

def tileCutBag (T:Site→Set E)(W:Set Site)(fw:W.Finite)(compact:∀i,IsCompact (T i))
    (non:∀i,(T i).Nonempty)(d:ℝ):Compacts (NonemptyCompacts E):=by
  have fin:({i|tileSelected T W d i}:Set Site).Finite:=fw.subset (fun _ hi=>hi.1)
  letI:Fintype {i//tileSelected T W d i}:=fin.fintype
  exact ⟨Set.range (footPiece T W fw compact non (d:=d)),(Set.finite_range _).isCompact⟩

theorem same_id_distance (f:Site→E)(T:Site→Set E)(W:Set Site)(fw:W.Finite)
    (center:∀i,f i∈T i)(compact:∀i,IsCompact (T i)){d e:ℝ}
    (ep:0≤e)(err:∀i z,z∈T i→dist z (f i)≤e)(x:{i//tileSelected T W d i}):
    dist (selectedPiece f W fw (fun i (h:tileSelected T W d i)=>h.1) x)
      (footPiece T W fw compact (fun i=>⟨f i,center i⟩) x)≤e:=by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  apply hausdorffDist_le_of_mem_dist ep
  · rintro a ⟨i,hi,rfl⟩
    exact ⟨f i,mem_iUnion₂.mpr ⟨i,hi,center i⟩,(dist_self (f i)).le.trans ep⟩
  · intro a ha
    obtain ⟨i,hi,hx⟩:=mem_iUnion₂.mp ha
    exact ⟨f i,⟨i,hi,rfl⟩,err i a hx⟩

theorem same_id_bag_distance (f:Site→E)(T:Site→Set E)(W:Set Site)(fw:W.Finite)
    (center:∀i,f i∈T i)(compact:∀i,IsCompact (T i))(d:ℝ){e:ℝ}
    (ep:0≤e)(err:∀i z,z∈T i→dist z (f i)≤e):
    edist (centerBagFromTileCutoff f T W fw d)
      (tileCutBag T W fw compact (fun i=>⟨f i,center i⟩) d)≤ENNReal.ofReal e:=by
  rw [Compacts.edist_eq]
  apply hausdorffEDist_le_of_mem_edist
  · rintro _ ⟨i,rfl⟩
    exact ⟨footPiece T W fw compact (fun i=>⟨f i,center i⟩) i,⟨i,rfl⟩,
      by rw [edist_dist];exact ENNReal.ofReal_le_ofReal (same_id_distance f T W fw center compact ep err i)⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨selectedPiece f W fw (fun x (h:tileSelected T W d x)=>h.1) i,⟨i,rfl⟩,
      by rw [edist_comm,edist_dist];exact ENNReal.ofReal_le_ofReal (same_id_distance f T W fw center compact ep err i)⟩

#print axioms same_id_distance
#print axioms same_id_bag_distance
end KiwiLean.R404.Triangular.RimRead.CCKRoom
end
