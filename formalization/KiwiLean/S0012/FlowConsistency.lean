import KiwiLean.S0012.ChoiceFlow
import KiwiLean.S0012.PrefixDimension

/-! Full Borel consistency of the child-choice flow. It is not limited to
cylinder tests: after reaching v, *all* continuation choices have their
original product law. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

theorem walkPrefix_add (T : ChoiceTable) (n k : ℕ) : walkPrefix T (n+k) =
    walkPrefix T n ++ walkPrefix (below T (walkPrefix T n)) k := by
  induction k with
  | zero => simp [walkPrefix]
  | succ k ih =>
    change walkPrefix T (n+k) ++ [T (walkPrefix T (n+k))] =
      walkPrefix T n ++ (walkPrefix (below T (walkPrefix T n)) k ++ [(below T (walkPrefix T n)) (walkPrefix (below T (walkPrefix T n)) k)])
    rw [ih,List.append_assoc]; rfl

private theorem eq_of_boundary_seq {x y : BoundaryRay} (h : x.seq=y.seq) : x=y := by
  cases x; cases y; congr

theorem choiceRay_at_visited (T : ChoiceTable) (v : Address) (h : walkPrefix T v.length = v) :
    choiceRay T = prependRay v (choiceRay (below T v)) := by
  apply eq_of_boundary_seq; funext n
  by_cases hn : n < v.length
  · have hh : rayPrefix (choiceRay T).seq v.length=v := (choice_prefix _ _).trans h
    simpa [prependRay,hn,rayPrefix] using congrArg (fun w : Address => w[n]?) hh
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
    rw [prependRay_tail]
    change T (walkPrefix T (v.length+k)) = (below T v) (walkPrefix (below T v) k)
    rw [walkPrefix_add,h]; rfl

abbrev coneCoords (v : Address) : Set Address := {u | ∃ w : Address, u=v++w}

theorem below_measurable_cone (v : Address) : Measurable[coords (coneCoords v)] (fun T => below T v) := by
  apply measurable_iff_comap_le.mpr
  change MeasurableSpace.comap (fun T : Tree=>fun w=>T (v++w)) _ ≤ _
  rw [MeasurableSpace.comap_process_pi]; apply iSup_le; intro w
  exact le_iSup_of_le (v++w) (le_iSup_of_le (show v++w ∈ coneCoords v from ⟨w,rfl⟩) le_rfl)

theorem past_cone_disjoint (v : Address) : Disjoint {u : Address | u.length<v.length} (coneCoords v) := by
  refine Set.disjoint_left.mpr ?_
  rintro u hu ⟨w,rfl⟩
  simp at hu

variable (P : Address → Measure ℕ) [∀ v, IsProbabilityMeasure (P v)]

/-- The probability restricted to a prefix cone really is a rescaled copy of
the descendant flow, as measures on all Borel boundary sets. -/
theorem choiceFlow_consistency (v : Address) {B : Set BoundaryRay} (hB : MeasurableSet B) :
    choiceFlow P (B ∩ addressCone v) = choiceFlow P (addressCone v) *
      choiceFlow (fun u => P (v++u)) (prependRay v ⁻¹' B) := by
  let A : Set ChoiceTable := {T | walkPrefix T v.length=v}
  let D : Set ChoiceTable := choiceRay ⁻¹' (prependRay v ⁻¹' B)
  have hD : MeasurableSet D := measurable_choiceRay ((prependRay_lipschitz v).continuous.measurable hB)
  have hA : MeasurableSet[coords {u : Address | u.length<v.length}] A := by
    have hm : Measurable[coords {u : Address | u.length<v.length}] (fun T => walkPrefix T v.length) :=
      measurable_of_reads_only (measurable_walkPrefix _) (fun _ _ h => walkPrefix_past_eq h)
    exact hm (measurableSet_singleton v)
  have hind : Indep (coords {u : Address | u.length<v.length}) (coords (coneCoords v)) (Measure.infinitePi P) :=
    indep_iSup_of_disjoint (fun u => (measurable_pi_apply u).comap_le)
      (iIndepFun_infinitePi (P := P) (X := fun _ x => x) (by fun_prop)) (past_cone_disjoint v)
  have he : choiceRay ⁻¹' addressCone v=A := by ext T; simp [addressCone,A]
  have hpre : choiceRay ⁻¹' (B ∩ addressCone v)=A ∩ (fun T => below T v) ⁻¹' D := by
    ext T
    rw [preimage_inter,he]
    by_cases h : T ∈ A
    · change walkPrefix T v.length=v at h
      have hc : choiceRay T ∈ B ↔ below T v ∈ D := by
        change choiceRay T∈B ↔ prependRay v (choiceRay (below T v))∈B
        rw [choiceRay_at_visited T v h]
      exact ⟨fun ⟨hb,ha⟩ => ⟨ha,hc.mp hb⟩,fun ⟨ha,hb⟩ => ⟨hc.mpr hb,ha⟩⟩
    · simp [h]
  have hp : MeasurePreserving (fun T => below T v) (Measure.infinitePi P) (Measure.infinitePi (fun u => P (v++u))) :=
    ⟨measurable_below _,Measure.map_infinitePi_infinitePi_of_inj (P := P) (f := fun u => v++u) (fun _ _ h => List.append_cancel_left h)⟩
  simp only [choiceFlow]
  rw [Measure.map_apply measurable_choiceRay (hB.inter (measurable_addressCone v)),hpre,
    (Indep_iff _ _ _).mp hind _ _ hA ((below_measurable_cone v) hD),hp.measure_preimage hD.nullMeasurableSet,
    Measure.map_apply measurable_choiceRay (measurable_addressCone v),he,
    Measure.map_apply measurable_choiceRay ((prependRay_lipschitz v).continuous.measurable hB)]

#print axioms choiceFlow_consistency
end
end KiwiLean.S0012
