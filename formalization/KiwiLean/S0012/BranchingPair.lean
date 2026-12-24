import KiwiLean.S0012.GaltonWatson

/-! The *joint measure* of the root offspring count and the entire forest.
Both components are functions of one GW tree; the asserted product law
comes from the independence of their coordinate sigma-fields. -/
namespace KiwiLean.S0012
open Set MeasureTheory ProbabilityTheory
noncomputable section

theorem root_not_strictDesc (v : Address) : v ∉ strictDesc v := by
  rintro ⟨i,w,he⟩
  have ha := congrArg List.length he
  simp at ha

theorem root_coord_outside (v : Address) :
    Measurable[coords (strictDesc v)ᶜ] (fun T : Tree => T v) :=
  measurable_coordOn (root_not_strictDesc v)

/-- The actual root and child-forest are jointly a product measure. -/
theorem root_forest_preserving (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun T : Tree => (T [],forest [] T)) (gw ν)
      (ν.prod (Measure.infinitePi (fun _ : ℕ => gw ν))) := by
  have hm := (measurable_pi_apply ([]:Address) : Measurable (fun T : Tree => T []))
  have hi := coords_independent ν (disjoint_compl_left (a := strictDesc []))
  have hI : IndepFun (fun T : Tree => T []) (forest []) (gw ν) :=
    indepFun_iff_measure_inter_preimage_eq_mul.mpr (fun s t hs ht =>
      (Indep_iff _ _ _).mp hi _ _ (root_coord_outside [] hs) (forest_measurable_desc [] ht))
  refine ⟨hm.prodMk (measurable_forest []),?_⟩
  exact (hI.map_prod_eq_prod_map_map hm.aemeasurable (measurable_forest []).aemeasurable).trans
    (congrArg₂ Measure.prod (root_preserving ν).map_eq (forest_preserving ν []).map_eq)

#print axioms root_forest_preserving
end
end KiwiLean.S0012
