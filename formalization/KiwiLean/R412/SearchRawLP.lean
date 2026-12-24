import KiwiLean.R412.SearchRawWords
import KiwiLean.R412.SearchForestBank
import KiwiLean.R412.SearchRowSchema
import KiwiLean.R412.RationalRows

/-! # The LP coefficient generator of an accepted guessed row

All numerical comparisons are in Nat, Bool or Rat. Source-dependent
label sets come from materialized tree distance matrices. Route orders
are finite fixed-shape advice. There is one common generator rather
than an LP chosen from a hidden optimal embedding. Its correctness
theorem is equality of the actual array and right-hand side at *every*
column indexing. The menu, installed host output and bit-time of a
complete solver are separate from this module.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 1000000
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Spread
variable {X : Type} [Fintype X] [DecidableEq X] {h D : ℕ} {b : Shape h} {g : Adj X}
  {xs : List X} {c : b.Clues X} (w : b.PreparedRow g xs c D)
abbrev Zs := b.Points (X := X)
abbrev count := Fintype.card (b.Points (X := X))
abbrev TreeId := Fin ((count (b := b) (X := X))^2)
abbrev Label := w.Pins × TreeId (b := b) (X := X) × b.Points (X := X)

def pinList (ord : b.WordOrder) : List w.Pins :=
  ord.edges.sigma (fun e => List.finRange (b.rowSteps g c D w.tag e+1))

def labelList (ord : b.WordOrder) : List w.Label :=
  ((w.pinList ord) ×ˢ ((List.finRange ((count (X := X) (b := b))^2)) ×ˢ b.points xs)).dedup

theorem label_cover (hx : ∀ x, x ∈ xs) (i : w.Label) :
    i ∈ w.labelList b.standardWords := by
  rcases i with ⟨⟨e,j⟩,t,z⟩
  apply List.mem_dedup.mpr
  exact List.mem_product.mpr ⟨List.mem_sigma.mpr ⟨b.standardWords_covers e,List.mem_finRange j⟩,
    List.mem_product.mpr ⟨List.mem_finRange t,b.points_complete hx z⟩⟩

def rowMark (j : w.Pins) : b.Points (X := X) :=
  (b.rowRuler g xs c D w.tag j.1).sites j.2

def rowRecords (o : X) := forest (b.augmented g c) (b.points xs) (Sum.inl o)
def rowBank (o : X) : ForestRead.Bank (b.Points (X := X)) ((count (X := X) (b := b))^2) :=
  let v := rowRecords (b := b) (c := c) (g := g) (xs := xs) o
  ForestRead.bake (b.augmented g c) (fun i => member v i.val) (b.points xs)

def stepD := distanceUnit h b.level.val D
def rangeD := 100*extent h*stepD (b := b) (D := D)

def beforeBit (e : b.Cells) (x y : b.Points (X := X)) :=
  let a := b.rowRuler g xs c D w.tag e
  decide (x=a.left ∨ y=a.right ∨ a.radial x+10*(stepD (b := b) (D := D):ℚ)<a.radial y)

def labelBit (bank : ForestRead.Bank (b.Points (X := X)) ((count (X := X) (b := b))^2))
    (i : w.Label) := decide (ForestRead.read bank.source.1 (w.rowMark i.1) i.2.2 ≤ rangeD (b := b) (D := D))

/-- No `Sheet`, hidden tree witnesses, real reader, or input-size-dependent
choice is an argument to this constructor. `ord` is bounded shape advice. -/
def write (ord : b.WordOrder) (o : X) : RawMatrix (b.Points (X := X)) w.Label b.RawRays b.Cells
    (b.rowSteps g c D w.tag) :=
  let bank := rowBank (b := b) (c := c) (g := g) (xs := xs) o
  { graph := b.augmented g c
    ordered := w.beforeBit
    paired := fun e => (b.rowRuler g xs c D w.tag e).pair
    tied := fun e => (b.rowRuler g xs c D w.tag e).tie
    route := b.routeRead w.tag
    parts := ord.parts w.tag
    site := fun e => (b.rowRuler g xs c D w.tag e).sites
    support := b.maskFrom w.tag
    labels := (w.labelList ord).filter (w.labelBit bank)
    points := fun i => ForestRead.ticketSet bank.source.1 (bank.trees[i.2.1.val]).1
      (b.points xs) (w.rowMark i.1) i.2.2 (rangeD (b := b) (D := D))
    z := fun i => i.2.2
    den := Fintype.card (TreeId (b := b) (X := X))
    scale := ScaleTable.entry (count (b := b) (X := X)) (directions h)
    K := ((10^14*(directions h+1)^8*(extent h)^2*
      Stretch.allowance 55296 3 (count (b := b) (X := X))*stepD (b := b) (D := D) : ℕ):ℚ) }

noncomputable section

theorem graph_physical {G : SimpleGraph X} (hg : Represents g G) (o : X) :
    (w.scheme o).graph = Hair.graph G c.1 := by
  ext x y
  cases x <;> cases y
  · exact hg _ _
  · exact decide_eq_true_iff
  · exact decide_eq_true_iff
  exact ⟨Bool.false_ne_true,False.elim⟩

theorem beforeBit_exact (o : X) (e : b.Cells) (x y : b.Points (X := X)) :
    w.beforeBit e x y=true ↔ ((w.scheme o).ruler e).before x y := by
  rw [beforeBit,decide_eq_true_eq,Ruler.before]
  apply or_congr_right
  apply or_congr_right
  change _ ↔ ((_ : ℚ):ℝ)+10*((stepD (b := b) (D := D) : ℕ):ℝ)<((_ : ℚ):ℝ)
  norm_cast

variable [Nonempty (TreeId (b := b) (X := X))]

theorem write_represents {G : SimpleGraph X} (hg : Represents g G) (hc : G.Connected)
    (hx : ∀ x, x ∈ xs) (hn : 2 ≤ count (b := b) (X := X)) (o : X) :
    RawMatrix.Represents (S := (w.scheme o).sheet) (w.write b.standardWords o) := by
  let A := w.scheme o
  let q := fun i : TreeId (b := b) (X := X) =>
    member (rowRecords (b := b) (c := c) (g := g) (xs := xs) o) i.val
  let bank := rowBank (b := b) (c := c) (g := g) (xs := xs) o
  have ha : Represents (b.augmented g c) A.graph := fun _ _ => Iff.rfl
  have hconn : A.graph.Connected := by rw [show A.graph=Hair.graph G c.1 from w.graph_physical hg o]; exact Hair.connected G c.1 hc
  have htree := (forest_spec (Sum.inl o) ha (b.points_complete hx) hconn hn).2.1
  have pread : ForestRead.read bank.source.1=A.graph.dist :=
    ForestRead.bank_source ha q (b.points xs) (b.points_complete hx)
  refine ⟨ha,w.beforeBit_exact o,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,
    b.routeRead_exact _ w.ok.2.1,b.localParts_exact _ w.ok.2.1,fun _ => rfl,rfl,?_,?_,
    rfl,rfl,rfl,rfl⟩
  · let d := w.labelList b.standardWords
    have nd : d.Nodup := List.nodup_dedup _
    apply (List.perm_ext_iff_of_nodup (nd.filter _) (nodup_toList _)).mpr
    intro u
    have hu : u ∈ d := w.label_cover hx u
    simp only [List.mem_filter,hu,true_and,labelBit,decide_eq_true_eq,Finset.mem_toList]
    change ForestRead.read bank.source.1 (w.rowMark u.1) u.2.2 ≤ _ ↔
      u ∈ univ.filter (fun t : w.Label => A.graph.dist (A.anchor t.1) t.2.2 ≤ A.radius)
    rw [pread,Finset.mem_filter]
    exact (and_iff_right (mem_univ u)).symm
  · funext i
    exact ForestRead.bank_ticket ha q i.2.1 (htree.tree i.2.1) (b.points xs)
      (b.points_complete hx) (w.rowMark i.1) i.2.2 (rangeD (b := b) (D := D))

theorem write_coefficients {G : SimpleGraph X} (hg : Represents g G) (hc : G.Connected)
    (hx : ∀ x, x ∈ xs) (hn : 2 ≤ count (b := b) (X := X)) (o : X)
    {m : ℕ} (J : (w.scheme o).sheet.Columns ↪ Fin m) :
    (w.write b.standardWords o).compile J=(w.scheme o).sheet.matrix J :=
  (w.write_represents hg hc hx hn o).compile_eq J

#print axioms write_represents
#print axioms write_coefficients
end
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
