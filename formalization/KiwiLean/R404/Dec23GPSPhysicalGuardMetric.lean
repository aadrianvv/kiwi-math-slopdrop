import KiwiLean.R404.Dec23GPSAlmostCrossing
import KiwiLean.R404.Dec23GPSQuadLawFromCrossings

/-! A mesh-independent finite collection of true geometrically separated
almost-crossing tests bounds the uniform-in-time metric discrepancy on the
*actual* scaled physical mosaic. Applies to any coupled random paths,
including cutoff switches in both time directions, and uses no
measurability of a supremum over an uncountable time interval. -/
noncomputable section
open Real Set TopologicalSpace Filter Metric MeasureTheory
open scoped Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane
variable {Ω T : Type*} [MeasurableSpace Ω]

def region (R : ℝ) (w : Config) := ⋃ i ∈ openSites w, tile R i
def adverse (R : ℝ) (q : GPSQuad.Quad Plane) (r : ℝ) (A B : Ω → T → Config) : Set Ω :=
  {u | ∃ t, GPSQuad.crossed (region R (A u t)) q ∧ ¬GPSQuad.almostCrossed (region R (B u t)) r q}

theorem finite_almost_metric (d : Set (GPSQuad.Quad Plane)) (hd : Dense d) {δ : ℝ} (pos : 0<δ) :
    ∃ G : Finset (GPSHereditary.Guard GPSQuad.Robust d), ∃ r : GPSHereditary.Guard GPSQuad.Robust d → ℝ,
      (∀ g,0<r g) ∧ ∀ (R : ℝ) (rp : 0<R) (A B : Ω → T → Config) (μ : Measure Ω) [IsFiniteMeasure μ],
      μ.real {u | ∃ t, δ≤dist (encode R rp (A u t)) (encode R rp (B u t))} ≤
        ∑ g : G, (μ.real (adverse R g.val.val.2 (r g.val) A B)+μ.real (adverse R g.val.val.2 (r g.val) B A)) := by
  have op : IsOpen {p : State × State | dist p.1 p.2 < δ} := isOpen_lt continuous_dist continuous_const
  obtain ⟨G,guards⟩ := GPSHereditary.finite_guard_pairs hd op (by intro a; change dist a a<δ; simpa using pos)
  have radii (g : GPSHereditary.Guard GPSQuad.Robust d) := GPSQuad.Robust.almost_controls g.property.2.2
  choose r hr ctl using radii
  refine ⟨G,r,hr,?_⟩
  intro R rp A B μ _
  let E (g : G) := adverse R g.val.val.2 (r g.val) A B ∪ adverse R g.val.val.2 (r g.val) B A
  have dir (g : G) (a b : Ω → T → Config) (u : Ω) (t : T)
      (h : GPSHereditary.alarm g.val (encode R rp (a u t)) (encode R rp (b u t))) :
      u ∈ adverse R g.val.val.2 (r g.val) a b := by
    refine ⟨t,(encode_exact R rp (a u t) _).mp h.1,fun near => ?_⟩
    exact h.2 ((encode_exact R rp (b u t) _).mpr (ctl g.val _ near))
  have sub : {u | ∃ t, δ≤dist (encode R rp (A u t)) (encode R rp (B u t))} ⊆ ⋃ g : G, E g := by
    rintro u ⟨t,bad⟩
    obtain ⟨g,gg,h⟩ := guards _ _ (not_lt.mpr bad)
    exact mem_iUnion.mpr ⟨⟨g,gg⟩,h.elim (fun h => Or.inl (dir ⟨g,gg⟩ A B u t h)) (fun h => Or.inr (dir ⟨g,gg⟩ B A u t h))⟩
  refine ((measureReal_mono (μ:=μ) sub).trans (measureReal_iUnion_fintype_le E)).trans (Finset.sum_le_sum (fun g _ => ?_))
  exact measureReal_union_le _ _

#print axioms finite_almost_metric
end KiwiLean.R404.Triangular.GPSPlane
