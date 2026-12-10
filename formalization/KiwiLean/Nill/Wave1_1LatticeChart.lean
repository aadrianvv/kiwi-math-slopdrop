import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Tactic.Abel

/-! Wave 1.1: exact lattice splitting for a primitive height map. -/
namespace KiwiLean.Wave1_1LatticeChart

/-- A primitive integral height map splits the lattice as height times its
kernel. The map uses an integral vector of height one, so it is valid before
passing to real coordinates. -/
def splitHeight {L : Type*} [AddCommGroup L]
    (u : L →ₗ[ℤ] ℤ) (e : L) (he : u e = 1) :
    L ≃ₗ[ℤ] ℤ × u.ker where
  toFun x := (u x, ⟨x - u x • e, by simp [LinearMap.mem_ker, he]⟩)
  invFun x := x.1 • e + x.2.val
  left_inv x := by simp [add_sub_cancel]
  right_inv x := by
    rcases x with ⟨a, k⟩
    have hk : u (k : L) = 0 := LinearMap.mem_ker.mp k.property
    apply Prod.ext
    · simp [he, hk]
    · apply Subtype.ext
      change a • e + (k : L) - u (a • e + (k : L)) • e = k
      simp [he, hk, add_sub_cancel_left]
  map_add' x y := by
    apply Prod.ext
    · exact map_add u x y
    · apply Subtype.ext
      change x + y - u (x + y) • e = (x - u x • e) + (y - u y • e)
      rw [map_add, add_zsmul]
      abel
  map_smul' a x := by
    apply Prod.ext
    · exact map_zsmul u a x
    · apply Subtype.ext
      change a • x - u (a • x) • e = a • (x - u x • e)
      rw [map_zsmul, zsmul_sub, smul_smul]
      rfl

@[simp] theorem splitHeight_fst {L : Type*} [AddCommGroup L]
    (u : L →ₗ[ℤ] ℤ) (e : L) (he : u e = 1) (x : L) :
    (splitHeight u e he x).1 = u x := rfl

/-- An onto map admits a height-adapted integral splitting, without any
restriction on the ambient lattice beyond its integer-module structure. -/
theorem exists_splitHeight {L : Type*} [AddCommGroup L]
    (u : L →ₗ[ℤ] ℤ) (hu : Function.Surjective u) :
    ∃ E : L ≃ₗ[ℤ] ℤ × u.ker, ∀ x, (E x).1 = u x := by
  obtain ⟨e, he⟩ := hu 1
  exact ⟨splitHeight u e he, fun _ => rfl⟩

/-- Finite-rank height-adapted coordinates. Choosing a PID basis of the
integral kernel gives genuine integer coordinates of codimension one. -/
theorem exists_height_chart {L : Type*} [AddCommGroup L] {d : ℕ}
    (b : Module.Basis (Fin (d + 1)) ℤ L)
    (u : L →ₗ[ℤ] ℤ) (hu : Function.Surjective u) :
    ∃ E : L ≃ₗ[ℤ] ℤ × (Fin d → ℤ), ∀ x, (E x).1 = u x := by
  obtain ⟨S,hS⟩ := exists_splitHeight u hu
  obtain ⟨m, bm⟩ := u.ker.basisOfPid b
  let E := S.trans ((LinearEquiv.refl ℤ ℤ).prodCongr bm.equivFun)
  have he := E.finrank_eq
  have hm : d = m := by
    rw [Module.finrank_eq_card_basis b] at he
    have hdm : d + 1 = 1 + m := by simpa [E] using he
    omega
  subst m
  exact ⟨E,hS⟩

end KiwiLean.Wave1_1LatticeChart

