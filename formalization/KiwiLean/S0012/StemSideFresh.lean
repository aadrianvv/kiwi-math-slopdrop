import KiwiLean.S0012.RouteDivergence
import KiwiLean.S0012.FreshSelection
import Mathlib.Data.List.Infix

/-! A capped waypoint event on a fixed stem and any measurable condition
on a side subtree have exactly product probability on the actual GW tree.
The side union bound therefore charges only the expected number of marked
stems, not all potentially explored trees. -/
namespace KiwiLean.S0012
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical BigOperators
noncomputable section

def stemCoords (w : Address) : Set Address := {x | x <+: w}
def subCoords (a : Address) : Set Address := {x | a <+: x}

theorem way_reads_stem (B D : ℕ) {w : Address} {T U : Tree} (h : EqOn T U (stemCoords w)) :
    way B D T w ↔ way B D U w := by
  induction w generalizing T U with
  | nil => change T []=D ↔ U []=D; rw [h (List.prefix_refl [])]
  | cons i w ih =>
    have hc : EqOn (below T [i]) (below U [i]) (stemCoords w) := by
      intro x hx; exact h (List.cons_prefix_cons.mpr ⟨rfl,hx⟩)
    have hroot := h (show []∈stemCoords (i::w) from List.nil_prefix)
    change T [] > i ∧ T []≤B ∧ way B D (below T [i]) w ↔ U [] > i ∧ U []≤B ∧ way B D (below U [i]) w
    rw [hroot,ih hc]

theorem measurableSet_way_stem (B D : ℕ) (w : Address) : MeasurableSet[coords (stemCoords w)] {T | way B D T w} :=
  (@measurableSet_setOfPred Tree (coords (stemCoords w)) (fun T => way B D T w)).mpr
    (measurable_of_reads_only (measurableSet_setOfPred.mp (measurableSet_way B D w)) (fun _ _ h => propext (way_reads_stem B D h)))

theorem side_not_prefix (B : ℕ) {w a : Address} (ha : a ∈ sideRoots B w) : ¬ a <+: w := by
  induction w generalizing a with
  | nil => simp [sideRoots] at ha
  | cons i w ih =>
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp h
      exact fun he => (Finset.mem_erase.mp hj).1 (List.cons_prefix_cons.mp he).1
    · obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp h
      exact fun he => ih hq (List.cons_prefix_cons.mp he).2

theorem measurable_below_cone (a : Address) : Measurable[coords (subCoords a)] (fun T => below T a) := by
  apply measurable_iff_comap_le.mpr
  change MeasurableSpace.comap (fun T : Tree => fun u => T (a++u)) _ ≤ _
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le; intro u
  exact le_iSup_of_le (a++u) (le_iSup_of_le (show a++u ∈ subCoords a from ⟨u,rfl⟩) le_rfl)

theorem side_way_independent (ν : Measure ℕ) [IsProbabilityMeasure ν] (B D : ℕ)
    {w a : Address} (ha : a ∈ sideRoots B w) {E : Set Tree} (hE : MeasurableSet E) :
    gw ν ({T | way B D T w} ∩ (fun T => below T a) ⁻¹' E) = gw ν {T | way B D T w} * gw ν E := by
  have hd : Disjoint (stemCoords w) (subCoords a) := Set.disjoint_left.mpr fun x hx hy =>
    side_not_prefix B ha (List.IsPrefix.trans hy hx)
  rw [(Indep_iff _ _ _).mp (coords_independent ν hd) _ _ (measurableSet_way_stem B D w) (measurable_below_cone a hE),
    (below_preserving ν a).measure_preimage hE.nullMeasurableSet]

theorem measurableSet_nearMarker (D L : ℕ) : MeasurableSet {T : Tree | nearMarker D L T} := by
  change MeasurableSet {T : Tree | ∃ v : Address, v.length≤L ∧ Legal T v ∧ T v=D}
  simp only [ofPred_exists]
  apply MeasurableSet.iUnion; intro v
  by_cases h : v.length≤L
  · simpa only [h,true_and,Set.ofPred_and] using (measurableSet_legal v).inter (measurableSet_eq_fun (measurable_pi_apply v) (measurable_const (a:=D)))
  · simp [h]

#print axioms side_way_independent
end
end KiwiLean.S0012
