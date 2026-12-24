import KiwiLean.R404.Dec23GPSLocalCollar
import KiwiLean.R404.Dec23GPSPhysicalGuardMetric
import KiwiLean.R404.Dec23GPSQuadRusso
import KiwiLean.R404.Dec23GPSUnstablePivot

/-! First changed site away from both terminal neighborhoods, on the true
nearest-hexagon mosaic. Sites added near endpoints are removed by geometric
continuum clipping, not by an independence or boundary-continuity axiom. -/
noncomputable section
open Real Set TopologicalSpace Filter Metric MeasureTheory
open scoped Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSCutoff GPSQuad

theorem protected_event_flip {R r : ℝ} (rp : 0<R) (pos : 0<r) (Q : Quad Plane)
    (sep : Disjoint (thickening r (side Q false)) (thickening r (side Q true)))
    (E : Set Config) (first : ∀u,crossed (region R u) Q → u∈E) (last : ∀u,u∈E → tubeCrossed (region R u) r Q)
    (a b : Config) (crossA : crossed (region R a) Q) (noB : ¬almostCrossed (region R b) r Q) :
    ∃ i∈around rp Q, ¬tile R i ⊆ collar Q r ∧ a i≠b i ∧ ∃ w : Config,
      (∀ j, w j=a j ∨ w j=b j) ∧
      w ∈ pivotal E i := by
  let F := around rp Q
  let T := F.filter (fun i => ¬tile R i ⊆ collar Q r)
  let x := mixture F b a
  let y := mixture T x b
  have xF (i : Site) (h : i∈F) : x i=a i := by simp [x,mixture,h]
  have xN (i : Site) (h : i∉F) : x i=b i := by simp [x,mixture,h]
  have eq : EqOn a x {i | (rectangle Q ∩ tile R i).Nonempty} :=
    fun {i} hi => (xF i (by simpa only [F,around,Set.Finite.mem_toFinset] using hi)).symm
  have yes : x∈E := first x ((GPSQuad.tile_reads Q eq).mp crossA)
  have cut : region R y \ collar Q r ⊆ region R b := by
    rintro u ⟨col,nC⟩
    obtain ⟨i,op,ut⟩ := mem_iUnion₂.mp col
    have non : ¬tile R i ⊆ collar Q r := fun inc => nC (inc ut)
    have h : y i=b i := by
      by_cases fr : i∈F
      · have mem : i∈T := Finset.mem_filter.mpr ⟨fr,non⟩
        simp [y,mixture,mem]
      · have nT : i∉T := fun e => fr (Finset.mem_filter.mp e).1
        simp [y,mixture,nT,xN i fr]
    exact mem_iUnion₂.mpr ⟨i,h.symm.trans (show y i=true from op),ut⟩
  have no : y∉E := fun h => noB (tube_trim pos sep cut (last _ h))
  obtain ⟨i,it,ne,w,hw,switch⟩ := intermediate_flip E T x b (fun e => no (e.mp yes))
  obtain ⟨fr,nC⟩ := Finset.mem_filter.mp it
  refine ⟨i,fr,nC,(xF i fr) ▸ ne,w,fun j => ?_,switch⟩
  rcases hw j with left|right
  · by_cases jF : j∈F
    · exact Or.inl (left.trans (xF j jF))
    · exact Or.inr (left.trans (xN j jF))
  · exact Or.inr right

theorem protected_tube_flip {R r : ℝ} (rp : 0<R) (pos : 0<r) (Q : Quad Plane)
    (sep : Disjoint (thickening r (side Q false)) (thickening r (side Q true)))
    (a b : Config) (crossA : crossed (region R a) Q) (noB : ¬almostCrossed (region R b) r Q) :
    ∃ i∈around rp Q, ¬tile R i ⊆ collar Q r ∧ a i≠b i ∧ ∃ w : Config,
      (∀ j, w j=a j ∨ w j=b j) ∧
      w ∈ pivotal {u | tubeCrossed (region R u) r Q} i :=
  protected_event_flip rp pos Q sep _ (fun _ => tube_of_crossed pos) (fun _ e => e) a b crossA noB

#print axioms protected_event_flip
#print axioms protected_tube_flip
end KiwiLean.R404.Triangular.GPSPlane
