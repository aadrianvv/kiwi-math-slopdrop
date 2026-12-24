import KiwiLean.P25a.OrderedCuts

/-! R407 §§3–8. The only patch inputs are now on single ordered
carriers. Totally indiscernible rows are handled separately using their
singleton repair and the separated interval law for tuples. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 KiwiLean.R418.CanonicalLayers
set_option autoImplicit false

variable {α : Type*} [Infinite α] [Countable α] [DecidableEq α] {G : GroupOn α}

theorem growth_of_carrier_patches (cl : Closed G) (o : ∀ n, Finite (TupleOrbits G α n))
    (rows : RowLaws G) (tail : TailLaw G) (seq : SequenceLaws G)
    (bound : UniformPatches G) (frame : ∃ h, Framing G h) : AtMostExponential G := by
  obtain ⟨h,hh⟩ := frame
  let m := h+h+5
  obtain ⟨b,hb⟩ := retained o ((m+1)+(m+1))
  apply exponential_of_cuts (b := b) (m := m) cl o
  intro W hw
  obtain ⟨I,ind,e,hit⟩ := hb W hw
  by_cases c : Carrier G I
  · exact c.cut cl (oligo_univ o) seq bound hh (by unfold m; omega) e hit
  apply rows.cut tail cl o (row_of_not_carrier ind c) (by unfold m; omega)
  let d := (Fin.castAddOrderEmb (m+1) (n := m+1)).trans e
  have large := many_side (I := I) (W := W) (X := Set.range I) d (fun _ => hit _)
    (fun i => Set.mem_range_self (d i))
  unfold m at large
  omega

/-- If every indiscernible sequence of singletons is totally
indiscernible, no carrier input is required. -/
theorem growth_without_carriers (cl : Closed G) (o : ∀ n, Finite (TupleOrbits G α n))
    (rows : RowLaws G) (tail : TailLaw G) (no : ∀ I, ¬Carrier G I) :
    AtMostExponential G := by
  apply growth_of_carrier_patches cl o rows tail
  · exact ⟨fun h => (no _ h).elim,fun h => (no _ h).elim,
      fun h _ => (no _ h).elim⟩
  · exact fun _ => ⟨0,fun _ h => (no _ h).elim⟩
  · exact ⟨0,fun _ h => (no _ h).elim⟩

#print axioms growth_of_carrier_patches
#print axioms growth_without_carriers
end KiwiLean.P25a
