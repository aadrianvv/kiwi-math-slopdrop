module
public import KiwiLean.Wave2_6LiftHull
public import KiwiLean.Wave2_6LiftExtreme
public import KiwiLean.Wave2_6Split

/-! The opposite-orthant construction in all dimensions at least four. -/
public section
namespace KiwiLean.Wave2_6

theorem opposite_orthant_certificate (r : ℕ) :
    ((liftHull r Qplus4 Qminus4).extremePoints ℝ).ncard = 2^(r+5)+5 ∧
    {z | liftEmbed z ∈ liftHull r Qplus4 Qminus4 ∧
      liftEmbed z ∉ (liftHull r Qplus4 Qminus4).extremePoints ℝ}.ncard = 5 := by
  refine ⟨liftHull_Qplus4_Qminus4_vertex_count r, ?_⟩
  rw [nonvertex_lattice_set liftEmbed_injective _ _
    (disjoint_liftGenerators_liftExtras r Qplus4 Qminus4)
    (liftHull_Qplus4_Qminus4_extremePoints r) liftHull4_lattice_mem_iff,
    Set.ncard_coe_finset,card_liftExtras]

/-- Every candidate quantitative Helly bound on the ordinary integer lattice
in dimension d ≥ 4 is at least 2^(d+1)+5. -/
theorem helly_lower_of_four_le {d t : ℕ} (hd : 4 ≤ d)
    (ht : IsHellyBound (@standardLattice d) 5 t) : 2^(d+1)+5 ≤ t := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hd
  have h := hellyBound_split (m := 4) (r := r) ht
  have hc := card_liftGenerators r card_Qplus4 card_Qminus4
  rw [show 4+r+1 = r+5 by omega, ← hc]
  apply card_le_hellyBound liftEmbed_injective (liftHull_convex r Qplus4 Qminus4)
    (liftGenerators r Qplus4 Qminus4) (liftExtras r)
    (Finset.card_pos.mp (show 0 < (liftGenerators r Qplus4 Qminus4).card from by rw [hc]; exact Nat.zero_lt_succ _)) (disjoint_liftGenerators_liftExtras _ _ _)
  · intro v hv
    rw [liftHull_Qplus4_Qminus4_extremePoints]
    exact ⟨v,hv,rfl⟩
  · exact liftHull4_lattice_mem_iff
  · rw [card_liftExtras]
    exact h

#print axioms opposite_orthant_certificate
#print axioms helly_lower_of_four_le
end KiwiLean.Wave2_6
