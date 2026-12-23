import KiwiLean.R412.SearchRawBudget
import KiwiLean.R412.TilePrepare
import KiwiLean.R412.TileGround
import KiwiLean.R412.ScaledUsed
import KiwiLean.R412.UsedHostNumbering

/-! # A genuine bounded distortion witness is read by one executable row

The existential hidden object is a *proof* of correctness, not a program input.
The tags, support masks and rational radial coordinates in the conclusion are
computed from the bounded row and the source adjacency, independently of it.
This covers geometric preprocessing up to the directional LP input, not the
rest of the full host algorithm. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search
open Adaptive Markers Stretch.Cone.Run Spread

variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}

namespace Shape

/-- The arithmetic presented to the LP uses only the guessed integer level,
augmented adjacency/owner clues and the two decoded endpoint names. -/
def radialTable {h : ℕ} (b : Shape h) [Fintype X] [DecidableEq X] (g : Adj X)
    (c : b.Clues X) (D : ℕ) (col : b.Points (X := X) → b.Palette) (e : b.Cells)
    (z : b.Points (X := X)) : ℚ :=
  b.radialAt g c (searchRadius h b.level.val D) col e z

end Shape

/-- The used host has already been numbered *before* running its geometric
preprocessing, so its physical peg and seam types are definitionally the ones
in the serial record. This avoids transporting graph paths through geometry. -/
structure Physical (H₀ : Diagram V₀ E₀) (G : SimpleGraph X) (D h : ℕ) where
  v : ℕ
  e : ℕ
  i : ℕ
  hv : v ≤ h
  he : e ≤ h
  hi : i ≤ h
  he₀ : 2 ≤ e
  budget : v+3*e ≤ h
  diagram : Diagram (Fin v) (Fin e)
  whole : diagram.Whole
  drawn : diagram.Drawn H₀
  w : Fin e → ℝ
  short : Finset (Fin e)
  Z : Type
  [metric : MetricSpace Z]
  run : Posts.Run G diagram w short D (distanceUnit h i D) (searchRadius h i D) Z

attribute [instance] Physical.metric

namespace Physical
variable (P : Physical H₀ G D h)

abbrev shape : Shape h :=
  ⟨⟨P.v,Nat.lt_succ_of_le P.hv⟩,⟨P.e,Nat.lt_succ_of_le P.he⟩,
    P.diagram.src,P.diagram.dst,P.short,P.diagram.deleted P.w P.short,
    ⟨P.i,Nat.lt_succ_of_le P.hi⟩⟩

abbrev clues : P.shape.Clues X := (P.run.owner,P.run.sample,P.run.probe)

def row [Fintype X] (hD : D ≤ 4*Fintype.card X) : Guess h X :=
  (⟨D,Nat.lt_succ_of_le hD⟩,⟨P.shape,P.clues⟩)

theorem row_mem [Fintype X] (hD : D ≤ 4*Fintype.card X) (o : X) (xs : List X)
    (hl : ∀ x, x ∈ xs) : P.row hD ∈ (Executable.stock h).serial o xs :=
  (Executable.stock h).complete o xs hl _

/-- Proof-only equivalence of the old geometric component names and the new
finite sets printed by the row. The program itself only uses `shape.paint`. -/
def baseName (c : P.diagram.Bases P.short) : ↥P.shape.components :=
  P.shape.paint c.property.choose

theorem baseName_paint (x : Fin P.v) :
    P.baseName ((P.diagram.shades P.short).paint x) = P.shape.paint x := by
  apply (P.shape.paint_eq _ _).mpr
  apply (P.diagram.component_iff P.short _ x).mp
  exact ((P.diagram.shades P.short).paint x).property.choose_spec

theorem baseName_inj : Function.Injective P.baseName := by
  intro a b hab
  obtain ⟨u,rfl⟩ := P.diagram.paint_onto P.short a
  obtain ⟨v,rfl⟩ := P.diagram.paint_onto P.short b
  rw [P.baseName_paint,P.baseName_paint] at hab
  exact (P.diagram.paint_iff P.short u v).mpr ((P.shape.paint_eq u v).mp hab)

def colourName : Posts.Palette P.diagram P.short → P.shape.Palette := Sum.map P.baseName id

theorem colourName_inj : Function.Injective P.colourName := by
  rintro (a|a) (b|b) hab
  · exact congrArg Sum.inl (P.baseName_inj (Sum.inl.inj hab))
  · cases hab
  · cases hab
  exact congrArg Sum.inr (Sum.inr.inj hab)

abbrev targetTag := fun z => P.colourName (P.run.area.tag z)

private theorem sideName (s : P.shape.Seams) (b : Bool) :
    P.colourName (P.run.marks.sides s b) = (P.shape.measurements P.clues).sides s b := by
  rcases s with ⟨e,k⟩
  fin_cases k <;> cases b <;>
    first | rfl | exact congrArg Sum.inl (P.baseName_paint _) 

theorem pegName (p : P.shape.Nodes) :
    P.colourName (P.run.area.sectors.tag p) = P.shape.pegTag p := by
  rw [P.run.labels]
  rcases p with (v|k)|q
  · exact congrArg Sum.inl (P.baseName_paint _)
  · exact congrArg Sum.inl (P.baseName_paint _)
  rfl

private theorem atPeg (p : P.shape.Nodes) :
    P.targetTag (.inr p) = P.shape.pegTag p := by
  have hp := P.run.area.peg p
  rw [P.run.port] at hp
  exact (congrArg P.colourName hp).trans (P.pegName p)

theorem endpoints_read (e : P.shape.Cells) :
    P.shape.pieceSources e = (Posts.graph P.diagram P.w P.short).src e ∧
    P.shape.pieceTargets e = (Posts.graph P.diagram P.w P.short).dst e := by
  have ends (i : Fin P.e) :
      severedDst P.diagram.dst (P.diagram.deleted P.w P.short) i =
        (P.diagram.stub (P.diagram.deleted P.w P.short)).dst i := by
    by_cases hi : i ∈ P.diagram.deleted P.w P.short <;> simp [severedDst,Diagram.stub,hi]
  rcases e with e|⟨l,k⟩
  · exact ⟨rfl,congrArg Sum.inl (ends e.val)⟩
  fin_cases k
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  exact ⟨rfl,congrArg Sum.inl (ends l.val)⟩

variable [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem represents_augmented {g : Adj X} (hg : Represents g G) :
    Represents (P.shape.augmented g P.clues) (Hair.graph G P.run.owner) := by
  rintro (a|a) (b|b)
  · exact hg _ _
  · exact ⟨of_decide_eq_true,fun h => decide_eq_true h⟩
  · exact ⟨of_decide_eq_true,fun h => decide_eq_true h⟩
  exact ⟨Bool.false_ne_true,False.elim⟩

omit [Fintype X] [DecidableEq X] in
private theorem passes : (P.shape.measurements P.clues).Passes
    (Hair.graph G P.run.owner) D P.targetTag := by
  intro x y hxy
  obtain ⟨same,diff⟩ := P.run.passes x y hxy
  refine ⟨fun h => congrArg P.colourName (same h),?_⟩
  intro s hs
  obtain ⟨hu,hv⟩ := diff s hs
  exact ⟨(congrArg P.colourName hu).trans (P.sideName _ _),
    (congrArg P.colourName hv).trans (P.sideName _ _)⟩

/-- The actual finite scan (including its choice of root) returns the whole
tag table of the hidden interpolation, up to the canonical finite names. -/
theorem table_exact {g : Adj X} (hg : Represents g G) {xs : List X} (hl : ∀ x, x ∈ xs) :
    ∃ t, P.shape.colourTable g xs P.clues D = some t ∧
      ∀ z, (t z).1 = P.targetTag z := by
  let j : Fin P.e := ⟨0,by have := P.he₀; omega⟩
  let p : P.shape.Nodes := .inl (.inl (P.diagram.src j))
  have hp := Executable.rawNodes_complete P.shape p
  cases hroot : Executable.rawNodes P.shape with
  | nil => simp [hroot] at hp
  | cons root l =>
    refine ⟨P.shape.colourFrom g xs P.clues D root,by simp [Shape.colourTable,hroot],?_⟩
    intro z
    change (Recovery.readTag _ _ _ (P.shape.pegTag root) _ _ _ z).1 = _
    rw [← P.atPeg root]
    exact Recovery.readTag_exact _ _ _ _ (P.represents_augmented hg) P.run.area.connected
      (P.shape.points_complete hl) (Executable.rawSeams_complete _ ) P.passes _

omit [DecidableEq X] in
/-- The *computed* mask is exactly the core of each physical cell, not a
superset or a bound on the number of possibilities. -/
theorem mask_exact {col : P.shape.Points (X := X) → P.shape.Palette}
    (hc : ∀ z, col z = P.targetTag z) (e : P.shape.Cells) :
    (P.shape.maskFrom col e : Set (P.shape.Points (X := X))) = P.run.area.core e := by
  ext z
  change z ∈ P.shape.maskFrom col e ↔ _
  rw [Shape.maskFrom_iff,hc,(P.endpoints_read e).1,(P.endpoints_read e).2,
    ← P.pegName,← P.pegName]
  exact or_congr P.colourName_inj.eq_iff P.colourName_inj.eq_iff

theorem radial_exact {g : Adj X} (hg : Represents g G)
    {col : P.shape.Points (X := X) → P.shape.Palette} (hc : ∀ z, col z = P.targetTag z)
    (e : P.shape.Cells) (z : P.shape.Points (X := X)) :
    (P.shape.radialTable g P.clues D col e z : ℝ) = (P.run.area.line e).ρ z := by
  let A := P.run.area.haloAxis e
  have left : A.left = Sum.inr (P.shape.pieceSources e) := by
    change P.run.area.port _ = _
    rw [P.run.port,(P.endpoints_read e).1]
  have right : A.right = Sum.inr (P.shape.pieceTargets e) := by
    change P.run.area.port _ = _
    rw [P.run.port,(P.endpoints_read e).2]
  have hd := halo_computes (P.represents_augmented hg) A (P.mask_exact hc e) rfl
  rw [left] at hd
  change (_ : ℝ) = Coarse.rho A.metric A.left A.right z
  rw [Shape.radialTable,Shape.radialAt,Coarse.rho,left,right]
  push_cast
  rw [hd,hd,hd]

end Physical

/-- Unconditional on any coverage, hidden panel, or finite code: every actual
scaled distortion witness has such a bounded physical row. -/
theorem scaled_physical [Fintype V₀] [Fintype E₀] [Nonempty E₀] [Fintype X] [Nontrivial X]
    (A : H₀.Scaled G D) (hg : G.Connected) (hD : 1 ≤ D) (x : X) :
    Nonempty (Physical H₀ G D (100*(1+Fintype.card V₀+Fintype.card E₀)^2)) := by
  classical
  let h := 100*(1+Fintype.card V₀+Fintype.card E₀)^2
  obtain ⟨V,E,vf,ef,Y,m,K,O,p,F,drawn,whole,edges,size,intr,inv⟩ := A.used hg x
  let _ := vf
  let _ := ef
  let _ := m
  let vi := Fintype.equivFin V
  let ei := Fintype.equivFin E
  have budget : Fintype.card V + 3*Fintype.card E ≤ h := size
  let K' := K.number vi ei
  let O' := numberedHost ei O
  let : Nonempty (Fin (Fintype.card E)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨i,hi,S,met,⟨r⟩⟩ := preprocess (H := K') (O := O') (whole.number vi ei)
    (intr.number vi ei) hg F hD (show 2 ≤ h by omega)
    (by simpa only [Fintype.card_fin] using size) inv
  let _ := met
  exact ⟨{
    v := Fintype.card V
    e := Fintype.card E
    i := i
    hv := by omega
    he := by omega
    hi := hi
    he₀ := edges
    budget := size
    diagram := K'
    whole := whole.number vi ei
    drawn := drawn.sub (K.numberInto vi ei)
    w := O'.length
    short := S
    Z := K'.StubSpace O'.length S h
    metric := met
    run := r }⟩

/-- The same row that is actually emitted by the polynomial-size stock supplies
all recovered cells, including clamped distances at off-support points. -/
theorem scaled_emitted_geometry [Fintype V₀] [Fintype E₀] [Nonempty E₀] [Fintype X]
    [Nontrivial X] [DecidableEq X] (A : H₀.Scaled G D) (hc : G.Connected) {g : Adj X}
    (hg : Represents g G) (hD : 1 ≤ D) (hu : D ≤ 4*Fintype.card X)
    (o : X) (xs : List X) (hl : ∀ x, x ∈ xs) (hs : xs.length = Fintype.card X) :
    let h := 100*(1+Fintype.card V₀+Fintype.card E₀)^2
    ∃ P : Physical H₀ G D h, P.row hu ∈ (Executable.stock h).serial o xs ∧
      ((Executable.stock h).serial o xs).length ≤ (Fintype.card X+2)^(degree h) ∧
      ∃ t, P.shape.colourTable g xs P.clues D = some t ∧
        (∀ z, (t z).1 = P.targetTag z) ∧
        ∀ e, (P.shape.maskFrom (fun z => (t z).1) e : Set _) = P.run.area.core e ∧
          ∀ z, (P.shape.radialTable g P.clues D (fun y => (t y).1) e z : ℝ) =
            (P.run.area.line e).ρ z := by
  intro h
  obtain ⟨P⟩ := scaled_physical A hc hD o
  obtain ⟨t,ht,tag⟩ := P.table_exact hg hl
  exact ⟨P,P.row_mem hu o xs hl,Executable.serial_polynomial h o xs hs,
    t,ht,tag,fun e => ⟨P.mask_exact tag e,P.radial_exact hg tag e⟩⟩

#print axioms scaled_emitted_geometry
#print axioms Physical.table_exact
#print axioms Physical.mask_exact
#print axioms Physical.radial_exact
#print axioms scaled_physical
end KiwiLean.R412.Routing.Diagram.Search
