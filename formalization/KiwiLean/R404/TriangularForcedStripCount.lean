import KiwiLean.R404.TriangularForcedStripStability
import KiwiLean.R404.SeededReservoirGeometry

/-! A fresh successful strip maps injectively to a reached selected
reservoir, using its literal strip index. It does not require the
sampled test circuit to be the selected circuit. -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular
namespace AnnularCandidate
variable {l t : ℕ} (C : AnnularCandidate 0 l) (ht : 0 < t) (h : 1200*t ≤ l)

abbrev ForceSelected (ω : Config) := C.forceStripModeOf ht h ω

abbrev ForceGeometry (ω : Config) := C.forceStripLayout ht h (C.ForceSelected ht h ω)

def ForceAttached (ω : Config) (seed : Site)
    (i : Fin (C.forceStripSize ht h (C.ForceSelected ht h ω))) : Prop :=
  ∃ x ∈ (C.ForceGeometry ht h ω).boundary i,
    Walk ((C.ForceGeometry ht h ω).exteriorSites (C.forceCircuit ω)) seed x

def goodStripPicked (henv : ∀ j : Fin (reservoirStripCount l t),
    ExteriorEnvelope (C.forcedStripCenter ht h j) t) {ω : Config} {seed : Site}
    (hs : seed ∈ C.boundary) (j : Fin (reservoirStripCount l t))
    (hj : ω ∈ C.chosenStripEvent ht h j) : C.ForcedPicked ht h (C.ForceSelected ht h ω) := by
  refine ⟨j,?_⟩
  obtain ⟨_,hD,_⟩ := C.chosenStrip_selected_attached_forceCircuit ht h j (henv j) hj hs
  rw [show (C.ForceSelected ht h ω) j = _ from hD]
  rfl

theorem goodStrip_attached (henv : ∀ j : Fin (reservoirStripCount l t),
    ExteriorEnvelope (C.forcedStripCenter ht h j) t) {ω : Config} {seed : Site}
    (hs : seed ∈ C.boundary) (j : Fin (reservoirStripCount l t))
    (hj : ω ∈ C.chosenStripEvent ht h j) :
    C.ForceAttached ht h ω seed
      (Fintype.equivFin _ (C.goodStripPicked ht h henv hs j hj)) := by
  let m := C.ForceSelected ht h ω
  let v := C.goodStripPicked ht h henv hs j hj
  let i : Fin (C.forceStripSize ht h m) := Fintype.equivFin _ v
  obtain ⟨D,hD,a,ha,hw⟩ :=
    C.chosenStrip_selected_attached_forceCircuit ht h j (henv j) hj hs
  have hp : C.forcePickedByIndex ht h m i = v :=
    (Fintype.equivFin _).symm_apply_apply _
  have hx : a ∈ (C.ForceGeometry ht h ω).boundary i := by
    let P (r : C.ForcedPicked ht h m) : Prop := a ∈ ((m r.val).get r.property).boundary
    change P (C.forcePickedByIndex ht h m i)
    apply (congrArg P hp).mpr
    change a ∈ ((m j).get v.property).boundary
    have hh : m j = some D := hD
    have he : (m j).get v.property = D :=
      Option.some.inj ((Option.some_get v.property).trans hh)
    rwa [he]
  have hg := C.forceStripLayout_opened ht h ω
  have hs' := C.forceStripLayout_seed_visible ht h m hs
  have hax := (C.ForceGeometry ht h ω).boundary_subset_exterior i hx
  exact ⟨a,hx,((C.ForceGeometry ht h ω).classify_walk_from hg hs' hw).1 hax⟩

theorem card_goodStrip_le_card_forceAttached (henv : ∀ j : Fin (reservoirStripCount l t),
    ExteriorEnvelope (C.forcedStripCenter ht h j) t) {ω : Config} {seed : Site}
    (hs : seed ∈ C.boundary) :
    Fintype.card {j : Fin (reservoirStripCount l t) // ω ∈ C.chosenStripEvent ht h j} ≤
      Fintype.card {i : Fin (C.forceStripSize ht h (C.ForceSelected ht h ω)) //
        C.ForceAttached ht h ω seed i} := by
  let F (j : {j : Fin (reservoirStripCount l t) // ω ∈ C.chosenStripEvent ht h j}) :
      {i : Fin (C.forceStripSize ht h (C.ForceSelected ht h ω)) // C.ForceAttached ht h ω seed i} :=
    ⟨Fintype.equivFin _ (C.goodStripPicked ht h henv hs j.val j.property),
      C.goodStrip_attached ht h henv hs j.val j.property⟩
  apply Fintype.card_le_of_injective F
  intro u v huv
  apply Subtype.ext
  have hh : (Fintype.equivFin (C.ForcedPicked ht h (C.ForceSelected ht h ω)))
      (C.goodStripPicked ht h henv hs u.val u.property) =
      (Fintype.equivFin (C.ForcedPicked ht h (C.ForceSelected ht h ω)))
      (C.goodStripPicked ht h henv hs v.val v.property) := congrArg Subtype.val huv
  have hh' := (Fintype.equivFin (C.ForcedPicked ht h (C.ForceSelected ht h ω))).injective hh
  exact congrArg (fun z : C.ForcedPicked ht h (C.ForceSelected ht h ω) => z.val) hh' 

#print axioms card_goodStrip_le_card_forceAttached
end AnnularCandidate
end KiwiLean.R404.Triangular
