module

public import KiwiLean.R420.MixedProduct
public import KiwiLean.R420.Boundary
import Mathlib.Tactic.LinearCombination

/-! # From a single family of row representatives to a separating height -/
public section
noncomputable section
namespace KiwiLean.R420.Origin
open Filter Topology Module
set_option autoImplicit false

variable {ι T V : Type*} [AddCommGroup T] [Module ℝ T]
    {B L : Submodule ℝ (V → ℝ)} {adj : V → V → Prop}


/-- The extra rows split off from the affine rows. The latter evaluate
by linear functionals on the homogeneous base coordinates. -/
structure Rows (B L : Submodule ℝ (V → ℝ)) (p : V → (ℝ × (ι → ℝ))) (T : Type*)
    [AddCommGroup T] [Module ℝ T] where
  z : T →ₗ[ℝ] L
  proj : L →ₗ[ℝ] T
  r : L →ₗ[ℝ] Dual ℝ (ℝ × (ι → ℝ))
  left : ∀ x, proj (z x) = x
  base : ∀ f : Dual ℝ (ℝ × (ι → ℝ)), (fun v => f (p v)) ∈ B
  kill : ∀ x : L, x.val ∈ B → proj x = 0
  split : ∀ (x : L) v, x.val v = (z (proj x)).val v + r x (p v)

namespace Rows
variable {p : V → (ℝ × (ι → ℝ))} (S : Rows B L p T)
  (C : T →ₗ[ℝ] T →ₗ[ℝ] (ℝ × (ι → ℝ)) →ₗ[ℝ] L)

@[expose] def lin : (ℝ × (ι → ℝ)) →ₗ[ℝ] T →ₗ[ℝ] T →ₗ[ℝ] T where
  toFun b := LinearMap.mk₂ ℝ (fun x y => S.proj (C x y b))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

@[expose] def quad (x y : T) : (ℝ × (ι → ℝ)) →ₗ[ℝ] (ℝ × (ι → ℝ)) →ₗ[ℝ] ℝ := S.r.comp (C x y)

@[expose] def eval (v : V) : Dual ℝ T :=
  (LinearMap.proj v).comp (L.subtype.comp S.z)

theorem lift {o : ι → ℝ} (sym : ∀ x y, C x y = C y x)
    (edges : ∀ v w, adj v w → ∀ x y,
      S.eval v x * S.eval w y + S.eval v y * S.eval w x =
        (C x y (p v)).val w + (C x y (p w)).val v)
    (near : ∀ᶠ u in 𝓝 o, ∀ x y t,
      S.lin C (1,u) (S.lin C (1,u) x y) t + S.quad C x y (1,u) (1,u) • t =
      S.lin C (1,u) x (S.lin C (1,u) y t) + S.quad C y t (1,u) (1,u) • x)
    [Fintype V] [FiniteDimensional ℝ T] [Nontrivial T] (G : PolyGraph B adj) (le : B ≤ L) :
    ∃ h ∈ B, Separates adj h ∧ (fun i => max (h i) 0) ∈ L := by
  let P : Lifted B adj T := {
    z := S.eval
    A := fun v => S.lin C (p v)
    Q := fun v w x y => S.quad C x y (p v) (p w) + S.quad C x y (p w) (p v)
    sym := fun v x y => congrArg (fun f : (ℝ × (ι → ℝ)) →ₗ[ℝ] L => S.proj (f (p v))) (sym x y)
    baseA := fun f x y => S.base (f.comp (S.proj.comp (C x y)))
    baseQ := fun v x y => B.add_mem (S.base (S.quad C x y (p v)))
      (S.base ((S.quad C x y).flip (p v)))
    symQ := fun _ _ _ _ => add_comm _ _
    edges := by
      intro v w e x y
      rw [edges v w e, S.split (C x y (p v)) w,S.split (C x y (p w)) v]
      change (_ + _ + (_ + _)) = (S.z (S.proj (C x y (p v)))).val w +
        (S.z (S.proj (C x y (p w)))).val v +
        (S.r (C x y (p v)) (p w) + S.r (C x y (p w)) (p v))
      abel
    assoc := fun v w => mixed_assoc (S.lin C) (S.quad C) near (p v) (p w)
    independent := fun x h => (S.left x).symm.trans (S.kill (S.z x) h)
  }
  exact P.crease G le fun x => (S.z x).property

#print axioms lift
end Rows
end KiwiLean.R420.Origin
