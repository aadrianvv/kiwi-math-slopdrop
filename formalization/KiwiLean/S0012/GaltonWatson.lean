import KiwiLean.S0012.Tree
import Mathlib.Probability.Independence.InfinitePi

/-! Galton–Watson trees on a single iid Ulam table.  Re-rooting, independent
child forests and freshness use literal coordinate sigma-fields, including
the degree of a stopping vertex but excluding all its strict descendants. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory

namespace KiwiLean.S0012

def gw (ν : Measure ℕ) [IsProbabilityMeasure ν] : Measure Tree :=
  Measure.infinitePi (fun _ : Address => ν)

instance (ν : Measure ℕ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (gw ν) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : Address => ν)))

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem below_preserving (v : Address) : MeasurePreserving
    (fun T => below T v) (gw ν) (gw ν) where
  measurable := measurable_below v
  map_eq := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Address => ν)
    (f := fun u => v ++ u) (fun _ _ h => List.append_cancel_left h)

theorem root_preserving : MeasurePreserving (fun T : Tree => T []) (gw ν) ν :=
  measurePreserving_eval_infinitePi (fun _ : Address => ν) []

def forest (v : Address) (T : Tree) (i : ℕ) : Tree := below T (v ++ [i])

@[fun_prop] theorem measurable_forest (v : Address) : Measurable (forest v) :=
  measurable_pi_iff.mpr (fun i => measurable_below (v ++ [i]))

private theorem childInj (v : Address) :
    Function.Injective (fun p : ℕ × Address => v ++ p.1 :: p.2) := by
  rintro ⟨i,u⟩ ⟨j,w⟩ h
  have hc := List.cons.inj (List.append_cancel_left h)
  exact Prod.ext hc.1 hc.2

theorem forest_preserving (v : Address) : MeasurePreserving (forest v) (gw ν)
    (Measure.infinitePi (fun _ : ℕ => gw ν)) where
  measurable := measurable_forest v
  map_eq := by
    let f := fun T : Tree => fun p : ℕ × Address => T (v ++ p.1 :: p.2)
    have h : (gw ν).map f = Measure.infinitePi (fun _ : ℕ × Address => ν) :=
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Address => ν) (childInj v)
    have hf : Measurable f := measurable_pi_iff.mpr (fun p => measurable_pi_apply _)
    have he : forest v = (MeasurableEquiv.curry ℕ Address ℕ) ∘ f := by
      funext T i w; simp [forest, below, f]
    rw [he, ← Measure.map_map (MeasurableEquiv.curry ℕ Address ℕ).measurable hf, h]
    exact Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Address) => ν)

def strictDesc (v : Address) : Set Address := {w | ∃ (i : ℕ) (u : Address), w = v ++ i :: u}

abbrev coordinate (w : Address) : MeasurableSpace Tree :=
  MeasurableSpace.comap (fun T : Tree => T w) inferInstance

abbrev coords (S : Set Address) : MeasurableSpace Tree := ⨆ w ∈ S, coordinate w

theorem measurable_coordOn {S : Set Address} {w : Address} (hw : w ∈ S) :
    Measurable[coords S] (fun T : Tree => T w) := by
  apply measurable_iff_comap_le.mpr
  exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)

theorem coords_le (S : Set Address) : coords S ≤ (inferInstance : MeasurableSpace Tree) :=
  iSup_le (fun w => iSup_le (fun _ => (measurable_pi_apply w).comap_le))

theorem coords_independent {S H : Set Address} (hd : Disjoint S H) :
    Indep (coords S) (coords H) (gw ν) := by
  apply indep_iSup_of_disjoint (fun w => (measurable_pi_apply w).comap_le) _ hd
  exact iIndepFun_infinitePi (P := fun _ : Address => ν) (X := fun _ x => x) (by fun_prop)

theorem forest_measurable_desc (v : Address) : Measurable[coords (strictDesc v)] (forest v) := by
  apply measurable_iff_comap_le.mpr
  change MeasurableSpace.comap (fun T : Tree => fun i w => T ((v ++ [i]) ++ w)) _ ≤ _
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le; intro i
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le; intro w
  exact le_iSup_of_le ((v ++ [i]) ++ w) (le_iSup_of_le (show (v ++ [i]) ++ w ∈ strictDesc v from ⟨i,w,by simp⟩) le_rfl)

/-- After any event determined without examining the strict descendants of
the terminal vertex, its entire child forest still has iid GW law. -/
theorem fresh_forest (v : Address) {A : Set Tree} (hA : MeasurableSet[coords (strictDesc v)ᶜ] A)
    {B : Set (ℕ → Tree)} (hB : MeasurableSet B) :
    gw ν (A ∩ (forest v ⁻¹' B)) = gw ν A * Measure.infinitePi (fun _ : ℕ => gw ν) B := by
  have hi := coords_independent ν (disjoint_compl_left (a := strictDesc v))
  rw [(Indep_iff _ _ _).mp hi _ _ hA (forest_measurable_desc v hB),
    (forest_preserving ν v).measure_preimage hB.nullMeasurableSet]

#print axioms KiwiLean.S0012.forest_preserving
#print axioms KiwiLean.S0012.fresh_forest
end KiwiLean.S0012
