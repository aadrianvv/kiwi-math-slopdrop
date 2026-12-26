import KiwiLean.R404.Dec25CorridorCalibratedCCKLeaf

/-! CCK selects a component by its FULL closed-hex support, not by the
diameter of its vertex centres. Keep exactly those site components on
both sides of the comparison. The reading map only uses the centres
thereafter; components at a cutoff tie may enter or leave a centre-cut
list, and no assertion identifying those two filters is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead.CCKRoom
open Set Metric TopologicalSpace GPSGate
open scoped Classical
variable {E:Type*} [MetricSpace E]

def footprint (T:Site→Set E)(W:Set Site)(x:Site):Set E:=⋃i∈component W x,T i
def tileSelected (T:Site→Set E)(W:Set Site)(d:ℝ)(x:Site):Prop :=
  x∈W ∧ d≤diam (footprint T W x)

def selectedPiece (place:Site→E)(W:Set Site)(fw:W.Finite){choose:Site→Prop}
    (valid:∀i,choose i→i∈W)(i:{z//choose z}):NonemptyCompacts E:=
  ⟨⟨place '' component W i.val,((finite_component fw i.val).image _).isCompact⟩,
    ⟨place i.val,i.val,Walk.refl (valid i.val i.property),rfl⟩⟩

def selectedBag (place:Site→E)(W:Set Site)(fw:W.Finite)(choose:Site→Prop)
    (valid:∀i,choose i→i∈W):Compacts (NonemptyCompacts E):=by
  have fin:({i|choose i}:Set Site).Finite:=fw.subset (fun i hi=>valid i hi)
  letI:Fintype {i//choose i}:=fin.fintype
  exact ⟨Set.range (selectedPiece place W fw valid),(Set.finite_range _).isCompact⟩

abbrev centerBagFromTileCutoff (place:Site→E)(T:Site→Set E)(W:Set Site)(fw:W.Finite)(d:ℝ):=
  selectedBag place W fw (tileSelected T W d) (fun _ hi=>hi.1)

theorem read_after_tile_cutoff (place:Site→E)(T:Site→Set E)
    (center:∀i,place i∈T i)(compact:∀i,IsCompact (T i))
    (W:Set Site)(fw:W.Finite)(d:ℝ)(A B:Set E)
    (apart:∀a∈A,∀b∈B,d≤dist a b):
    across W (place ⁻¹' A) (place ⁻¹' B) ↔
      ∃ V∈centerBagFromTileCutoff place T W fw d,
        ((V:Set E)∩A).Nonempty ∧ ((V:Set E)∩B).Nonempty:=by
  constructor
  · rintro ⟨i,ai,j,bj,path⟩
    have wi:Walk W i i:=Walk.refl path.1
    have iw:place i∈footprint T W i:=mem_iUnion₂.mpr ⟨i,wi,center i⟩
    have jw:place j∈footprint T W i:=mem_iUnion₂.mpr ⟨j,path,center j⟩
    have bd:Bornology.IsBounded (footprint T W i):=((finite_component fw i).isCompact_biUnion (fun x _=>compact x)).isBounded
    have big:tileSelected T W d i:=⟨path.1,(apart _ ai _ bj).trans (dist_le_diam_of_mem bd iw jw)⟩
    let x:{i//tileSelected T W d i}:=⟨i,big⟩
    exact ⟨selectedPiece place W fw (fun _ h=>h.1) x,⟨x,rfl⟩,
      ⟨place i,⟨i,wi,rfl⟩,ai⟩,⟨place j,⟨j,path,rfl⟩,bj⟩⟩
  · rintro ⟨_,⟨z,rfl⟩,⟨_,⟨i,wi,rfl⟩,ai⟩,⟨_,⟨j,wj,rfl⟩,bj⟩⟩
    exact ⟨i,ai,j,bj,(show Walk W z.val i from wi).symm.trans wj⟩

theorem score_after_tile_cutoff (place:Site→E)(T:Site→Set E)
    (center:∀i,place i∈T i)(compact:∀i,IsCompact (T i))
    (W:Set Site)(fw:W.Finite)(d:ℝ)
    (f:Bool→E→ℝ)(fc:∀i,Continuous (f i))(nn:∀i x,0≤f i x)(t:Bool→ℝ)(cap q:ℝ)(bound:q≤cap)
    (apart:∀a∈aperture f t q false,∀b∈aperture f t q true,d≤dist a b):
    across W (place ⁻¹' aperture f t q false) (place ⁻¹' aperture f t q true) ↔
      manyScore f fc t cap (centerBagFromTileCutoff place T W fw d)<q:=by
  rw [read_after_tile_cutoff place T center compact W fw d _ _ apart,one_cluster_all f fc nn t cap q bound]
  constructor
  · rintro ⟨V,hV,⟨x,mx,ax⟩,⟨y,my,by'⟩⟩
    exact ⟨V,hV,fun i=>by cases i <;> first | exact ⟨x,mx,ax⟩ | exact ⟨y,my,by'⟩⟩
  · rintro ⟨V,hV,hits⟩
    obtain ⟨x,mx,ax⟩:=hits false
    obtain ⟨y,my,by'⟩:=hits true
    exact ⟨V,hV,⟨x,mx,ax⟩,⟨y,my,by'⟩⟩

#print axioms read_after_tile_cutoff
#print axioms score_after_tile_cutoff
end KiwiLean.R404.Triangular.RimRead.CCKRoom
end
