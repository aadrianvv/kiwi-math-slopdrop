module

public import KiwiLean.R420.MinimalLift
import Mathlib.Tactic.LinearCombination

public section

/-! # The cone vertices form a flat in the base configuration

On cone vertices, every extra row agrees with a base row obtained
from the square of that extra row. A vertex in their base span
satisfies the same projected quadratic relations. Its diagonal
equation then forces agreement of the extra coordinate as well.
-/
noncomputable section
namespace KiwiLean.R420.Lifted
open Module
set_option autoImplicit false

variable {V K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    {B : Submodule K (V → K)} {adj : V → V → Prop}
    {P : Lifted B adj T} {E : Submodule K T}

omit [CharZero K] in
theorem Cone.square {v : V} (h : P.Cone E v) {x : T} (hx : x ∈ E) :
    P.A v x x = (2 * P.z v x) • x := by
  have e := h _ hx _ hx
  rw [P.tangent_eq,sub_eq_zero,← add_smul,← two_mul] at e
  exact e

theorem interpolate {x : T} (hx : x ∈ E) :
    ∃ b ∈ B, ∀ v, P.Cone E v → P.z v x = b v := by
  by_cases z : x = 0
  · exact ⟨0,B.zero_mem,fun v _ => z ▸ map_zero (P.z v)⟩
  obtain ⟨f,_,eq⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule K T) →ₗ[K] K) z 1
  refine ⟨_,B.smul_mem (2:K)⁻¹ (P.baseA f x x),fun v h => ?_⟩
  change _ = (2:K)⁻¹ * f (P.A v x x)
  rw [h.square hx,map_smul,eq,smul_eq_mul,mul_one,inv_mul_cancel_left₀ (by norm_num)]

variable (refl : ∀ v, adj v v)
    (star : ∀ v, ∀ b ∈ B, (∀ w, adj v w → b w = 0) → b = 0)
    {w : V} (span : ∀ b ∈ B, (∀ v, P.Cone E v → b v = 0) → b w = 0)

include span in
omit [CharZero K] in
private theorem extend_square {x : T} (hx : x ∈ E) {b : V → K} (hb : b ∈ B)
    (fit : ∀ v, P.Cone E v → P.z v x = b v) :
    P.A w x x = (2 * b w) • x := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  have g := span _ (B.sub_mem (P.baseA f x x) (B.smul_mem (2*f x) hb)) (by
    intro v hv
    change f (P.A v x x) - 2*f x*b v = 0
    rw [hv.square hx,map_smul,fit v hv,smul_eq_mul]
    ring)
  change f (P.A w x x) - 2*f x*b w = 0 at g
  rw [map_sub,map_smul,smul_eq_mul]
  linear_combination g

include span star refl in
private theorem extend_tangent_square {x : T} (hx : x ∈ E) :
    P.tangent w x x = 0 := by
  obtain ⟨b,hb,fit⟩ := interpolate (P:=P) hx
  have e := extend_square span hx hb fit
  have q := span _ (B.add_mem (B.smul_mem (2*b w) hb) (P.baseQ w x x)) (by
    intro v hv
    change 2*b w*b v + P.Q w v x x = 0
    have j := vanishing star (hv x hx x hx) w
    rw [e,map_smul,smul_eq_mul,fit v hv,P.symQ v w] at j
    exact j)
  change 2*b w*b w + P.Q w w x x = 0 at q
  have h := P.edges w w (refl w) x x
  rw [e,map_smul,smul_eq_mul] at h
  have sq : (P.z w x - b w)^2 = 0 := by
    linear_combination h/2 + q/2
  rw [P.tangent_eq,e,sub_eq_zero,← add_smul,← two_mul,sub_eq_zero.mp (sq_eq_zero_iff.mp sq)]

include star refl in
theorem cone_flat (w : V) (out : ¬ P.Cone E w) :
    ∃ b ∈ B, (∀ v, P.Cone E v → b v = 0) ∧ b w ≠ 0 := by
  by_contra! h
  apply out
  intro x hx y hy
  have e := extend_tangent_square refl star h (E.add_mem hx hy)
  simp only [map_add,LinearMap.add_apply] at e
  rw [
    extend_tangent_square refl star h hx,extend_tangent_square refl star h hy,
    zero_add,add_zero,P.tangent_symm w y x] at e
  have eq : (2:K) • P.tangent w x y = 0 := by rw [two_smul,e]
  exact (smul_eq_zero.mp eq).resolve_left (by norm_num)

#print axioms cone_flat
end KiwiLean.R420.Lifted
