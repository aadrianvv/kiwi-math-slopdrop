module

public import KiwiLean.R420.CircuitExteriorPivot
import Mathlib.Tactic.Linarith

/-! # Connectivity after deleting the singular dual vertex

All other vertices of a support-row polyhedron are assumed simple.
No connectedness, dual graph, or shelling is assumed. The geometric
adjacency here is literal exchange of one tight inequality. The result
gives the exterior connectivity needed to normalize both circuit-wall
traces on just one unchanged facet.
-/
public section
noncomputable section
namespace KiwiLean.R420.DualPivot
set_option autoImplicit false
variable {V : Type*} [DecidableEq V] [Fintype V] {H : Submodule ℝ (V → ℝ)}
variable {t : V → ℝ}
local notation "N" => Nodes H t

@[expose] def Adjacent (t : V→ℝ) (x y : Nodes H t) : Prop :=
  ∃ j ∈ active t x.val, ∃ k ∉ active t x.val,
    active t y.val = insert k ((active t x.val).erase j)

omit [DecidableEq V] in
theorem punctured_objective (s x₀ : N) (ne : x₀ ≠ s) :
    ∃ (m : N) (_ : m ≠ s) (f : H →ₗ[ℝ] ℝ),
      (∀ x ≠ s, f s.val < f x.val) ∧ ∀ x ≠ m, f x.val < f m.val := by
  classical
  let a := -(tightObjective t s)
  have away (x : N) (nx : x≠s) : a s.val < a x.val := neg_lt_neg (unique_max s x nx)
  obtain ⟨m,_,top⟩ := Finset.exists_max_image (Finset.univ : Finset N) (fun u => a u.val)
    ⟨s,Finset.mem_univ _⟩
  have nm : m ≠ s := fun e => (away x₀ ne).not_ge (e ▸ top _ (Finset.mem_univ x₀))
  let b := tightObjective t m
  let U := (Finset.univ : Finset N).erase s
  let rat (x : N) := (b s.val-b x.val)/(a x.val-a s.val)
  obtain ⟨z,_,mx⟩ := Finset.exists_max_image U rat
    ⟨x₀,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩⟩
  let c := max (rat z) 0 + 1
  have pos : 0<c := by dsimp [c]; linarith [le_max_right (rat z) (0:ℝ)]
  let f := c • a + b
  refine ⟨m,nm,f,?_,?_⟩
  · intro x nx
    have le := mx x (Finset.mem_erase.mpr ⟨nx,Finset.mem_univ _⟩)
    have cmp : rat x<c := by dsimp [c]; linarith [le_max_left (rat z) (0:ℝ)]
    have lt := (div_lt_iff₀ (sub_pos.mpr (away x nx))).mp cmp
    change c*a s.val+b s.val < c*a x.val+b x.val
    linarith
  intro x nx
  change c*a x.val+b x.val < c*a m.val+b m.val
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (top _ (Finset.mem_univ x)) pos.le)
    (unique_max m x nx)

theorem reached_exterior {d : ℕ} (s x : N) (nx : x≠s)
    (center : ∀ u : H, (∀ v, u.val v ≤ 0) → u=0)
    (simple : ∀ y : N, y≠s → (active t y.val).card=d ∧
      ∀ j ∈ active t y.val, ∃ u : H, CardinalAt (active t y.val) j u) :
    ∃ (m : N) (_ : m≠s) (f : H →ₗ[ℝ] ℝ), ∀ z ≠ s, z ≠ m →
      ∃ w ≠ s, f z.val < f w.val ∧ Adjacent t z w := by
  obtain ⟨m,ms,f,bottom,top⟩ := punctured_objective s x nx
  refine ⟨m,ms,f,?_⟩
  intro z zs zm
  obtain ⟨h,lt,j,jF,k,kF,sub,_⟩ := next center z (simple z zs).2 m f (top z zm)
  have hs : h≠s := fun e => ((bottom z zs).trans lt).ne (e ▸ rfl)
  have kE : k ∉ (active t z.val).erase j := fun e => kF (Finset.mem_of_mem_erase e)
  have card : (insert k ((active t z.val).erase j)).card = d := by
    rw [Finset.card_insert_of_notMem kE,Finset.card_erase_add_one jF,(simple z zs).1]
  refine ⟨h,hs,lt,j,jF,k,kF,(Finset.eq_of_subset_of_card_le sub ?_).symm⟩
  rw [card,(simple h hs).1]

/-- Every label preserved by a geometric neighboring pivot outside s
is constant throughout the punctured dual graph. -/
theorem exterior_connected {d : ℕ} (s : N)
    (center : ∀ u : H, (∀ v, u.val v ≤ 0) → u=0)
    (simple : ∀ y : N, y≠s → (active t y.val).card=d ∧
        ∀ j ∈ active t y.val, ∃ u : H, CardinalAt (active t y.val) j u)
    {Y : Type*} (label : N → Y)
    (pivot : ∀ z w : N, z≠s → w≠s → Adjacent t z w → label z=label w)
    (x y : N) (nx : x≠s) (ny : y≠s) : label x=label y := by
  classical
  obtain ⟨m,ms,f,next'⟩ := reached_exterior s x nx center simple
  let E := {z : N // z≠s}
  let m' : E := ⟨m,ms⟩
  have endAt := Anchored.exterior_of_descent (A:=E) (fun z => -f z.val.val) m'
    (fun z => label z.val=label m) rfl (fun z ne => ?_)
  · exact (endAt ⟨x,nx⟩).trans (endAt ⟨y,ny⟩).symm
  obtain ⟨w,ws,lt,adj⟩ := next' z.val z.property (fun e => ne (Subtype.ext e))
  exact ⟨⟨w,ws⟩,neg_lt_neg lt,fun ew => (pivot _ _ z.property ws adj).trans ew⟩

#print axioms reached_exterior
#print axioms exterior_connected
end KiwiLean.R420.DualPivot
