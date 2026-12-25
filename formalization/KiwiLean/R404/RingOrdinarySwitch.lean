import KiwiLean.R404.RingWiredExterior
import KiwiLean.R398.CardyCrossing
import KiwiLean.R404.TriangularCylinderHarris

/-! # A solid square switch uses no recolored observable

The white-minus-black test is exactly the product of two ordinary
bank-to-inner-shoulder connectivity indicators and one ordinary
non-crossing indicator on the punctured configuration. The three
reads are measurable in the same exterior bits. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead
open Set MeasureTheory KiwiLean.R398.Arm.Transform.Stop.Cardy
open scoped Classical

def paint (C : Set Site) (c : Bool) (w : Config) : Config :=
  fun z => if z ∈ C then c else w z

def punctured (Q : Quad) (C : Set Site) (w : Config) : Set Site :=
  (openSites w ∩ Q.sites) \ C

def exterior (Q : Quad) (C P T : Set Site) : Set Config :=
  {w | across (punctured Q C w) P T}

def triple (Q : Quad) (C : Set Site) : Set Config :=
  (exterior Q C Q.source (shore C) ∩ exterior Q C Q.target (shore C)) \
    exterior Q C Q.source Q.target

theorem exterior_reads (Q : Quad) (C P T : Set Site) :
    ReadsColors (Q.sites \ C) (exterior Q C P T) := by
  intro u v eq
  have same : punctured Q C u = punctured Q C v := by
    ext x
    constructor
    · rintro ⟨⟨col,hq⟩,off⟩
      exact ⟨⟨(eq ⟨hq,off⟩).symm.trans col,hq⟩,off⟩
    rintro ⟨⟨col,hq⟩,off⟩
    exact ⟨⟨(eq ⟨hq,off⟩).trans col,hq⟩,off⟩
  change across (punctured Q C u) P T ↔ across (punctured Q C v) P T
  rw [same]

theorem exterior_measurable (Q : Quad) (C P T : Set Site) :
    MeasurableSet (exterior Q C P T) :=
  (exterior_reads Q C P T).measurableSet Q.domain.1.sdiff

theorem triple_measurable (Q : Quad) (C : Set Site) : MeasurableSet (triple Q C) :=
  ((exterior_measurable ..).inter (exterior_measurable ..)).diff (exterior_measurable ..)

theorem paint_switch (Q : Quad) (C : Set Site) (fit : C ⊆ Q.sites)
    (connected : ∀ x ∈ C, ∀ y ∈ C, Walk C x y)
    (off : Disjoint C (Q.source ∪ Q.target)) (w : Config) :
    (paint C true w ∈ Q.event ∧ paint C false w ∉ Q.event) ↔ w ∈ triple Q C := by
  have plus : openSites (paint C true w) ∩ Q.sites = punctured Q C w ∪ C := by
    ext z
    by_cases h : z ∈ C
    · simp [openSites,paint,punctured,h,fit h]
    simp [openSites,paint,punctured,h]
  have minus : openSites (paint C false w) ∩ Q.sites = punctured Q C w := by
    ext z
    by_cases h : z ∈ C <;> simp [openSites,paint,punctured,h]
  change (across (openSites (paint C true w) ∩ Q.sites) Q.source Q.target ∧
    ¬across (openSites (paint C false w) ∩ Q.sites) Q.source Q.target) ↔ _
  rw [plus,minus,wired_switch connected off]
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
  tauto

theorem square_paint_switch (Q : Quad) (a : Site) (n : ℕ)
    (fit : boxAround a n ⊆ Q.sites)
    (off : Disjoint (boxAround a n) (Q.source ∪ Q.target)) (w : Config) :
    (paint (boxAround a n) true w ∈ Q.event ∧ paint (boxAround a n) false w ∉ Q.event) ↔
      w ∈ triple Q (boxAround a n) :=
  paint_switch Q _ fit (fun _ hx _ hy => walk_boxAround hx hy) off w

#print axioms square_paint_switch
#print axioms triple_measurable
end KiwiLean.R404.Triangular.RimRead
