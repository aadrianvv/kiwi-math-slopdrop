import KiwiLean.R412.SearchRecoveredPorts
import KiwiLean.R412.SearchRecoveredTracks
import KiwiLean.R412.HostLayout

/-! The orientation, both end-stop flags, and the complete fixed-host
socket layout of every genuine chart pull back to the decoded row.
The split, flips, piece and vertex embeddings are preserved literally. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 450000
open Finset
noncomputable section
namespace KiwiLean.R412.Routing.Scheme.LocalComparison
open Adaptive
variable {X J K I F E B C L M : Type} [Fintype L] [Fintype M]
  {R : Scheme X J I B L E} {A : Scheme X K F C M E} {i : C ≃ B} {j : L ≃ M}
  (G : LocalComparison R A i j) {V : A.Catalogue}

include G in
omit [Fintype L] [Fintype M] in
private theorem src_back (l : L) (c : B) (h : R.atlas.graph.src l=c) :
    A.atlas.graph.src (j l)=i.symm c := by
  apply i.injective
  rw [←G.chart.src,h,i.apply_symm_apply]

include G in
omit [Fintype L] [Fintype M] in
private theorem tag_back (x : X) (c : B) (h : R.atlas.tag x=c) :
    A.atlas.tag x=i.symm c := by
  apply i.injective
  rw [←G.chart.tag,h,i.apply_symm_apply]

variable [DecidableEq L] [DecidableEq M] [Fintype X] [Fintype E] [Fintype J] [Fintype K]
  [Fintype I] [Nonempty I] [Fintype F] [Nonempty F]

def axes (Z : V.Axes) : (G.catalogue V).Axes where
  reverse l := Z.reverse (j l)
  flip l := ((congrArg Z.reverse (G.chart.rev l)).trans (Z.flip _))
  distinct l := by rw [G.chart.src,G.chart.dst]; exact fun h => Z.distinct _ (i.injective h)
  ends l := by
    dsimp only
    rw [G.chart.gate,G.chart.long,(G.read _).left,(G.read _).right]
    exact Z.ends _
  far x l h := by
    rw [G.chart.src,G.chart.tag,i.injective.eq_iff] at h
    exact (G.remote _ _).mpr ((G.chart.rev l).symm ▸ Z.far x _ h)
  short c e he := by
    obtain ⟨d,rfl⟩ := i.surjective c
    rw [G.chart.short] at he
    rw [(G.read e).radial,(G.read e).right,G.unit]
    exact Z.short d e he
  direct x e hx he := by
    rw [(G.read e).radial,G.chart.project]
    exact Z.direct x e (fun h => hx ((G.aux x).mpr h)) ((G.chart.incident_at x e).mp he)
  complete c x hx e he := Z.complete (i.symm c) x (G.tag_back x c hx) e ((G.chart.incident_at x e).mp he)
  orientation c l hl f h := Z.orientation (i.symm c) (j l) (G.src_back l c hl) f (h.trans (G.chart.long l))

variable {N : V.Junctions} (P : N.Ports) (W : A.Tracks) (H : A.LocalTests) (Z : V.Axes)
include G
theorem stops (S : Catalogue.Junctions.Stops Z (P.roads W H)) :
    Catalogue.Junctions.Stops (G.axes Z) ((G.ports N P).roads (G.tracks W) (G.pull H)) where
  left c f hf := by
    obtain ⟨l,hl,he,hv⟩ := S.left (i.symm c) f hf
    obtain ⟨a,rfl⟩ := j.surjective l
    exact ⟨a,(G.chart.src a).trans ((congrArg i hl).trans (i.apply_symm_apply c)),(G.chart.long a).trans he,hv⟩
  right c f hf hI := by
    obtain ⟨l,hl,he,hv⟩ := S.right (i.symm c) f hf hI
    obtain ⟨a,rfl⟩ := j.surjective l
    exact ⟨a,(G.chart.src a).trans ((congrArg i hl).trans (i.apply_symm_apply c)),(G.chart.long a).trans he,hv⟩

def linkage {U V₀ E₀ T : Type} {H₀ : Diagram V₀ E₀}
    (Q : Catalogue.Junctions.Linkage (P.roads W H) H₀ U T) :
    Catalogue.Junctions.Linkage ((G.ports N P).roads (G.tracks W) (G.pull H)) H₀ U T where
  split := Q.split
  flip := Q.flip
  sockets := {
    vertex := Q.sockets.vertex
    piece := Q.sockets.piece
    first := fun e => (Q.sockets.first e).trans (congrArg Sum.inl (G.read e).left.symm)
    last := fun e h => (Q.sockets.last e h).trans (congrArg Sum.inl (G.read e).right.symm)
    tip := Q.sockets.tip
    ports := fun x => (Q.sockets.ports x).trans (exists_congr fun e => (G.onPort N e x).symm)
    unused := Q.sockets.unused }

#print axioms axes
#print axioms stops
#print axioms linkage
end KiwiLean.R412.Routing.Scheme.LocalComparison
