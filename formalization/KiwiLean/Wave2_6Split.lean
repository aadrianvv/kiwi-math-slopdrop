module
public import KiwiLean.Wave2_6Helly
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Prod

/-! Transfer the finite-family Helly property between standard coordinates
and a split into two coordinate blocks. -/
@[expose] public section
namespace KiwiLean.Wave2_6

def splitCoordinates (m r : ℕ) (R : Type) :
    (Fin (m+r) → R) ≃ ((Fin m → R) × (Fin r → R)) where
  toFun f := (fun i => f (i.castAdd r), fun i => f (i.natAdd m))
  invFun x := Fin.append x.1 x.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv _ := Prod.ext (funext fun _ => Fin.append_left _ _ _) (funext fun _ => Fin.append_right _ _ _)

def splitReal (m r : ℕ) : (Fin (m+r) → ℝ) ≃ₗ[ℝ] ((Fin m → ℝ) × (Fin r → ℝ)) where
  toEquiv := splitCoordinates m r ℝ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def standardLattice {d : ℕ} (z : Fin d → ℤ) : Fin d → ℝ := fun i => z i

theorem standardLattice_injective {d : ℕ} : Function.Injective (@standardLattice d) := by
  intro x y he
  funext i
  have h : (x i : ℝ) = (y i : ℝ) := congrFun he i
  exact_mod_cast h

/-- Pull back every convex set along the real coordinate equivalence. The
integer coordinate equivalence preserves the cardinality of every intersection. -/
theorem hellyBound_split {m r k t : ℕ}
    (ht : IsHellyBound (@standardLattice (m+r)) k t) :
    IsHellyBound (fun z : (Fin m → ℤ) × (Fin r → ℤ) =>
      (standardLattice z.1, standardLattice z.2)) k t := by
  intro ι inst A hA hfull
  let s := splitReal m r
  let e := splitCoordinates m r ℤ
  let g := fun z : (Fin m → ℤ) × (Fin r → ℤ) => (standardLattice z.1, standardLattice z.2)
  have hc (i : ι) : Convex ℝ (s ⁻¹' A i) := (hA i).linear_preimage s.toLinearMap
  have hf : {z | ∀ i, standardLattice z ∈ s ⁻¹' A i} = e ⁻¹' {z | ∀ i, g z ∈ A i} := rfl
  obtain ⟨S,hS,hs⟩ := ht ι (fun i => s ⁻¹' A i) hc
    (by rw [hf, Set.encard_preimage_of_bijective e.bijective]; exact hfull)
  refine ⟨S,hS,?_⟩
  change (e ⁻¹' {z | ∀ i ∈ S, g z ∈ A i}).encard = _ at hs
  rwa [Set.encard_preimage_of_bijective e.bijective] at hs

end KiwiLean.Wave2_6
