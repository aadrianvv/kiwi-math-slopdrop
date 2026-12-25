module

public import KiwiLean.R420.Annihilator
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination

public section

/-! # Vertex algebra of a quadratic lift

T indexes the extra rows of the lift and B the base rows. Evaluating a
lifted product at a base point gives a linear part A and a scalar part
with polarization Q. The mixed associativity identity is the coefficient
of a product of two independent base directions in associativity.

At a vertex v subtract the value of each extra row there. The resulting
product has values which agree with base rows throughout the closed star.
Its annihilator is itself closed under every product of the original lift.
-/
noncomputable section
namespace KiwiLean.R420
open Module
set_option autoImplicit false

variable {V K T : Type*} [Field K] [AddCommGroup T] [Module K T]

structure Lifted (B : Submodule K (V → K)) (adj : V → V → Prop) (T : Type*)
    [AddCommGroup T] [Module K T] where
  z : V → Dual K T
  A : V → T →ₗ[K] T →ₗ[K] T
  Q : V → V → T → T → K
  sym : ∀ v x y, A v x y = A v y x
  baseA : ∀ (f : Dual K T) x y, (fun w => f (A w x y)) ∈ B
  baseQ : ∀ v x y, (fun w => Q v w x y) ∈ B
  symQ : ∀ v w x y, Q v w x y = Q w v x y
  edges : ∀ v w, adj v w → ∀ x y, z v x * z w y + z v y * z w x =
    z w (A v x y) + z v (A w x y) + Q v w x y
  assoc : ∀ v w x y t,
    A v (A w x y) t + A w (A v x y) t + Q v w x y • t =
    A v x (A w y t) + A w x (A v y t) + Q v w y t • x
  independent : ∀ x, (fun v => z v x) ∈ B → x = 0

namespace Lifted
variable {B : Submodule K (V → K)} {adj : V → V → Prop}
    (P : Lifted B adj T)

@[expose] def Closed (E : Submodule K T) := ∀ v, ∀ x ∈ E, ∀ y ∈ E, P.A v x y ∈ E

@[expose] def tangent (v : V) : T →ₗ[K] T →ₗ[K] T :=
  LinearMap.mk₂ K (fun x y => P.A v x y - (P.z v x • y + P.z v y • x))
    (fun _ _ _ => by simp [add_smul,smul_add]; abel)
    (fun _ _ _ => by simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]; module)
    (fun _ _ _ => by simp [add_smul,smul_add]; abel)
    (fun _ _ _ => by simp only [map_smul,smul_eq_mul]; module)

theorem tangent_eq (v : V) (x y : T) :
    P.tangent v x y = P.A v x y - (P.z v x • y + P.z v y • x) := rfl

theorem tangent_symm (v : V) (x y : T) : P.tangent v x y = P.tangent v y x := by
  rw [tangent_eq,tangent_eq,P.sym,add_comm (P.z v x • y)]

theorem residual (v w : V) (e : adj v w) (x y : T) :
    P.z w (P.tangent v x y) = -(P.z v (P.A w x y) + P.Q v w x y) := by
  rw [tangent_eq,map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,P.edges v w e]
  abel

variable (refl : ∀ v, adj v v)

include refl in
theorem tangent_assoc [CharZero K] (v : V) (x y t : T) :
    P.tangent v (P.tangent v x y) t = P.tangent v x (P.tangent v y t) := by
  have a := P.assoc v v x y t
  have e := P.residual v v (refl v) x y
  have g := P.residual v v (refl v) y t
  conv_lhs => rw [tangent_eq,e,tangent_eq]
  conv_rhs => rw [tangent_eq,g,tangent_eq]
  simp only [map_sub,map_add,map_smul,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,smul_sub,smul_add,neg_smul,add_smul]
  have h := P.edges v v (refl v) x y
  have k := P.edges v v (refl v) y t
  linear_combination (norm := module) (1/2 : K) • a - (1/2 : K) • h • t + (1/2 : K) • k • x

variable {P} {E : Submodule K T} (closed : P.Closed E)

include closed in
theorem Closed.tangent {x y : T} (v : V) (hx : x ∈ E) (hy : y ∈ E) :
    P.tangent v x y ∈ E := by
  rw [tangent_eq]
  exact E.sub_mem (closed v _ hx _ hy) (E.add_mem (E.smul_mem _ hy) (E.smul_mem _ hx))

variable (P E)

@[expose] def annihilator (v : V) : Submodule K T where
  carrier := {x | x ∈ E ∧ ∀ y ∈ E, P.tangent v x y = 0}
  zero_mem' := ⟨E.zero_mem,fun _ _ => by simp⟩
  add_mem' := fun a b => ⟨E.add_mem a.1 b.1,fun y hy => by
    rw [map_add,LinearMap.add_apply,a.2 y hy,b.2 y hy,add_zero]⟩
  smul_mem' := fun c _ a => ⟨E.smul_mem c a.1,fun y hy => by
    rw [map_smul,LinearMap.smul_apply,a.2 y hy,smul_zero]⟩

variable {P E} {v : V} (star : ∀ v, ∀ b ∈ B, (∀ w, adj v w → b w = 0) → b = 0)
include star in
theorem vanishing {x y : T} (h : P.tangent v x y = 0) (w : V) :
    P.z v (P.A w x y) + P.Q v w x y = 0 := by
  have z := star v _ (B.add_mem (P.baseA (P.z v) x y) (P.baseQ v x y)) (by
    intro u hu
    exact neg_eq_zero.mp ((P.residual v u hu x y).symm.trans (by rw [h,map_zero])))
  exact congrFun z w

include closed star in
theorem Closed.annihilator (v : V) : P.Closed (P.annihilator E v) := by
  intro w x hx y hy
  refine ⟨closed w _ hx.1 _ hy.1,fun t ht => ?_⟩
  have a {b : T} (hb : b ∈ E) :
      P.A v x b = P.z v x • b + P.z v b • x :=
    sub_eq_zero.mp (hx.2 b hb)
  have e : P.A v y t = P.z v y • t + P.z v t • y :=
    sub_eq_zero.mp (hy.2 t ht)
  have g := P.assoc v w x y t
  rw [a hy.1,a (closed w _ hy.1 _ ht),e] at g
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] at g
  have q := vanishing star (hx.2 y hy.1) w
  have r := vanishing star (hy.2 t ht) w
  rw [tangent_eq]
  linear_combination (norm := module) g - q • t + r • x

#print axioms Closed.annihilator
end Lifted
end KiwiLean.R420
