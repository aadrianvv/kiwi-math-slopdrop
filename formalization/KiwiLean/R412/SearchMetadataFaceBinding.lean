import KiwiLean.R412.SearchMetadataFacePort
import KiwiLean.R412.SearchMetadataNamedImage
import KiwiLean.R412.SearchMetadataNumericFits
import KiwiLean.R412.SearchMetadataSnapshotBoard
/-! Correctness of the public, graph-free FacePage at the actual
printed indices. All typed casts here are proof-only. The numerical
truths are about the original Code on every arbitrary accepted row. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "S" => (a.currentImage p scr).1
local notation "R" => a.z.2.key.rowSteps (edgeVal (rowEdge a.rows)) (clues a.o a.z.2) a.z.1.val a.w.tag
local notation "N" => Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n)
abbrev pageKeys:=snapshot_keys a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
theorem pageDims : (S).degreeMax=N ∧ (S).col.length=a.w.numCols ∧ (S).rank=R := by
  have B:=snapshot_columns a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
  exact ⟨B.2.2,(congrArg List.length B.2.1).trans
    (a.w.metadataAlphabet_spec a.z.2.key.standardPrint List.mem_finRange).1,
    funext (savedCount_exact a.rows a.o a.z a.t a.base a.w a.colour a.d)⟩
def publishedFace :=
  let Z:=a.pageDims p scr;(S).faceAt (a.pageKeys p scr) a.o Z.1 Z.2.1 Z.2.2
theorem publishedFace_public :
    HEq (a.publishedFace p scr) ((S).facePage (a.pageKeys p scr) a.o) :=
  (S).faceAt_public (a.pageKeys p scr) a.o _ _ _
variable [Nonempty a.z.2.key.Cells]
local notation "T" => (a.w.toCode p scr a.o List.mem_finRange).scales
theorem published_column (j:Fin (N+1)) (e:a.z.2.key.Cells)
    (q:RulerIndex (a.z.2.key.Points (X:=Fin a.n)) a.w.Label (R e)):
    (((a.publishedFace p scr).face j e).col q).1=(T).columns j e q := by
  let Z:=a.pageDims p scr;let K:=a.pageKeys p scr
  let l:a.w.Column:=.inr (j,⟨e,q⟩)
  have B:=Snapshot.cast_ruler_name (X:=a.z.2.key.Points (X:=Fin a.n)) (I:=a.w.Label)
    Z.2.2.symm Z.1.symm j e q
  apply Fin.ext
  change ((S).keyedColumn K _).1.val=_
  rw [←B]
  exact sem_column a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits l
theorem publishedFace_reads (y:TapeRow a.w.numCols) : (a.publishedFace p scr).Reads T y := by
  let Z:=a.pageDims p scr;let K:=a.pageKeys p scr
  have L:=a.labelCells_for_buckets p scr
  have Q:=snapshot_scalars a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
    a.G a.graph a.conn a.two a.trees
  have S0:=snapshot_columns a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
  let X:=a.z.2.key.Points (X:=Fin a.n)
  have rail (e:a.z.2.key.Cells) (i:Fin (R e+1)):=snapshot_rail a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps
    p scr a.hits e (.inl a.o) i
  have F:=a.all_scalars_fit p scr 0
  refine ⟨?_,?_,fun _=>L.1,fun _ i=>L.2.1 i,fun _ i _=>⟨L.2.2.2.2.1,L.2.2.2.1 i⟩,?_,?_,?_,?_⟩
  · intro j e
    refine ⟨fun x z=>congrArg y.point (a.published_column p scr j e (.inl (x,z))),
      fun i x=>congrArg y.point (a.published_column p scr j e (.inr (i,.inl x))),
      fun i=>(rail e i).2.2.1,(rail e (Fin.last _)).2.2.2.2,?_⟩
    exact a.w.metadataNorm a.z.2.key.standardWords (Route.candidates a.z.2.key.RawRays) a.o a.w.numCols
      (a.w.listing a.z.2.key.standardPrint List.mem_finRange).column.toEmbedding e
  · intro x;change x∈(S).points;rw [S0.1];exact a.z.2.key.points_complete List.mem_finRange x
  · intro e i _ x
    change ((S).edgeMember K e i x).1=true↔x∈(T).labels.points i ∩ (T).support e
    rw [(S).edgeMember_eq,Bool.and_eq_true,Finset.mem_inter]
    exact and_congr (L.2.2.1 i x) (snapshot_guards a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits e x).1
  · intro j
    exact ⟨(a.all_scalars_fit p scr j.val).2.2.2.2.2.2.1,Q.2.2.2.2.2.2 j.val⟩
  · exact ⟨F.2.2.1.1,Q.2.2.1⟩
  · exact ⟨F.2.1.1,Q.2.1⟩
#print axioms publishedFace_public
#print axioms published_column
#print axioms publishedFace_reads
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
