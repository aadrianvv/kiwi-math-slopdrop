import KiwiLean.P6b.BoxMesh
import KiwiLean.P6b.CapRounding

/-! A down-closed exceptional set is measured on the projected graph;
outside it the returning coordinates lie in a bounded simplex. -/
namespace KiwiLean.P6b
open KiwiLean.P6a Finset Filter
open scoped Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem label_feasible (G : SimpleGraph V) {K : ℕ} (hK : 0 < K)
    {x : V → ℕ} (hx : x ∈ grid G K) :
    Feasible G (fun v ↦ (x v : ℝ)/(K:ℝ)) := by
  intro S hS
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  exact_mod_cast mem_grid.mp hx S hS

theorem fiber_one (G : SimpleGraph V) (u : V) {z : ℝ} (hz : 0 ≤ z)
    (P : (Remaining u → ℝ) → Prop) (hP : Box.Down P)
    (hcap : ∀ x : V → ℝ, Feasible G x → (∀ v, 0 ≤ x v) →
      ¬P (fun v ↦ x v.val) → x u ≤ z) :
    gridVolume G ≤ Box.restrictedVolume (dropVertex G u) P +
      gridVolume (dropVertex G u) * z := by
  apply gridVolume_dropVertex_cap G u (fun K ↦ FloorParts.big K z)
    (Box.restrictedGrid (dropVertex G u) P) (floor_cap_plus_ratio hz)
    (Box.restricted_limit _ _ hP)
  intro K x hx
  by_cases hK : 0 < K
  · by_cases hp : P (fun v : Remaining u ↦ ((restrictLabel u x v : ℕ):ℝ)/(K:ℝ))
    · exact Or.inl ((Box.mem_restricted _ _).mpr ⟨restrictLabel_mem G u hx,hp⟩)
    · exact Or.inr (floor_cap_condition hz hK
        (hcap _ (label_feasible G hK hx) (fun _ ↦ by positivity) hp))
  · have H : x u ≤ K := by simpa using mem_grid.mp hx {u} (by simp)
    exact Or.inr (by omega)

theorem fiber_two (G : SimpleGraph V) (u : V) (w : Remaining u)
    (edge : G.Adj u w.val) {z : ℝ} (hz : 0 < z)
    (P : (RemainingTwo u w → ℝ) → Prop) (hP : Box.Down P)
    (hcap : ∀ x : V → ℝ, Feasible G x → (∀ v, 0 ≤ x v) →
      ¬P (fun v ↦ x v.val.val) → x u + x w.val ≤ z) :
    gridVolume G ≤ Box.restrictedVolume (dropVertex (dropVertex G u) w) P / 2 +
      gridVolume (dropVertex (dropVertex G u) w) * (z^2/2) := by
  apply gridVolume_dropTwo_cap G u w edge (fun K ↦ FloorParts.big K z)
    (Box.restrictedGrid (dropVertex (dropVertex G u) w) P)
    (FloorParts.big_tendsto (fun _ ↦ z) tendsto_const_nhds hz)
    (floor_cap_ratio hz.le) (Box.restricted_limit _ _ hP)
  intro K x hx
  by_cases hK : 0 < K
  · by_cases hp : P (fun v : RemainingTwo u w ↦ ((restrictTwo u w x v : ℕ):ℝ)/(K:ℝ))
    · exact Or.inl ((Box.mem_restricted _ _).mpr
        ⟨restrictLabel_mem (dropVertex G u) w (restrictLabel_mem G u hx),hp⟩)
    · apply Or.inr
      apply floor_cap_condition hz.le hK
      rw [Nat.cast_add,add_div]
      exact hcap _ (label_feasible G hK hx) (fun _ ↦ by positivity) hp
  · have H : x u ≤ K := by simpa using mem_grid.mp hx {u} (by simp)
    have H' : x w.val ≤ K := by simpa using mem_grid.mp hx {w.val} (by simp)
    exact Or.inr (by omega)

#print axioms fiber_one
#print axioms fiber_two
end
end KiwiLean.P6b
