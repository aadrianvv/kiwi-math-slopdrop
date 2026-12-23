import KiwiLean.R412.SearchLocalComparison
import KiwiLean.R412.CatalogueMenu

/-! Give the row's own LP scheme a physical panel catalogue with the
original cuts, roots, outputs and flags, even when the colour and ray names
and the pin and tree label types differ. This is a geometric proof, not
an extra parameter passed to the executable row. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 450000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Scheme.LocalComparison
open Adaptive
variable {X J K I F B C L M E : Type} [Fintype L] [Fintype M]
  {R : Scheme X J I B L E} {A : Scheme X K F C M E} {i : C ≃ B} {j : L ≃ M}
  (G : LocalComparison R A i j) {c : B} {d : C} (hc : c=i d)

omit [Fintype L] [Fintype M] in
include G hc in
private theorem local_src (l : L) (h : R.atlas.graph.src l=c) : A.atlas.graph.src (j l)=d :=
  i.injective ((G.chart.src l).symm.trans (h.trans hc))

def star {V E' : Type} (P : A.StarShape d V E') : R.StarShape c V E' where
  cut := P.cut
  name := P.name
  reverse := P.reverse
  active x hx f := (G.chart.incident_at x (P.name f)).mpr
    (P.active x (i.injective ((G.chart.tag x).symm.trans (hx.trans hc))) f)
  exits l hl f hne := by
    obtain ⟨e,he,hlen,hinner,hgate⟩ := P.exits (j l) (G.local_src hc l hl) f
      (fun he => hne (he.trans (G.chart.long l).symm))
    refine ⟨e,he.trans (G.chart.long l).symm,?_,hinner,fun f => ?_⟩
    · simpa only [G.unit,(G.read (P.name e)).radial,(G.read (P.name e)).right] using hlen
    have H := hgate f
    dsimp only at H ⊢
    simpa only [Ruler.sameSite,G.chart.gate,(G.read (P.name f)).tie,
      (G.read (P.name f)).left,(G.read (P.name f)).right] using H

def panel (P : A.Panel d) : R.Panel c where
  V := P.V
  F := P.F
  K := P.K
  edges := P.edges
  leaves := P.leaves
  nonempty := P.nonempty
  S := G.star hc P.S
  o := P.o
  leaf := P.leaf
  root := P.root
  spans := P.spans
  back := P.back
  front := P.front
  pin l hl f hn e he g := P.pin (j l) (G.local_src hc l hl) f
    (fun h => hn (h.trans (G.chart.long l).symm)) e (he.trans (G.chart.long l)) g
  form := P.form

def catalogue (C₀ : A.Catalogue) : R.Catalogue where
  panel c := G.panel (i.apply_symm_apply c).symm (C₀.panel (i.symm c))

variable [DecidableEq B] [DecidableEq C]

/-- At each fixed printed colour the recovery changes only the tag used
by the selector. It preserves the *actual* name with all its hidden finite
types, not merely the underlying size or existence of a matching name. -/
theorem panel_name (P : A.Panel d) (p : P.Pick) :
    (G.panel hc P).nameQ p=P.nameQ p := by
  have he : (fun x => decide (R.atlas.tag x=c))=(fun x => decide (A.atlas.tag x=d)) := by
    funext x
    simp only [G.chart.tag,hc,i.injective.eq_iff]
  unfold Panel.nameQ
  congr 1

#print axioms star
#print axioms catalogue
#print axioms panel_name
end KiwiLean.R412.Routing.Scheme.LocalComparison
