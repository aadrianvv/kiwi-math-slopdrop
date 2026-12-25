module

public import KiwiLean.R420.LocalQuadratic
public import KiwiLean.R420.Product
import Mathlib.Tactic.LinearCombination

/-! # Mixed associativity from products at interior origins

Fix a complement T of the affine rows among the invisible rows. The
restriction of its product to a fiber is encoded by a T-valued linear
coefficient A and an ordered scalar quadratic coefficient q. We only
need to identify the product in each fiber. No continuous choice of
multiplication tables or of sections is used. -/
public section
noncomputable section
namespace KiwiLean.R420.Origin
open Filter Topology
set_option autoImplicit false

variable {ι T R : Type*} [AddCommGroup T] [Module ℝ T]
    [CommRing R] [Algebra ℝ R] {W : Submodule ℝ R} {l : R}
local notation "U" => ℝ × (ι → ℝ)

theorem fiber_assoc (M : Natural.Table W l) (i : T →ₗ[ℝ] W)
    (proj : W →ₗ[ℝ] T) (left : ∀ x, proj (i x) = x)
    (kill : proj ⟨l,M.unit⟩ = 0)
    (a : T →ₗ[ℝ] T →ₗ[ℝ] T) (q : T → T → ℝ)
    (law : ∀ x y, M.mul (i x) (i y) = i (a x y) + q x y • (⟨l,M.unit⟩ : W))
    (x y t : T) : a (a x y) t + q x y • t = a x (a y t) + q y t • x := by
  have h := congrArg proj (M.assoc (i x) (i y) (i t))
  rw [law,law,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    map_add (M.mul (i x)),map_smul (M.mul (i x)),M.one,M.comm (i x) ⟨l,M.unit⟩,
    M.one,law,law] at h
  simpa only [map_add,map_smul,left,kill,smul_zero,add_zero] using h

theorem mixed_assoc (A : U →ₗ[ℝ] T →ₗ[ℝ] T →ₗ[ℝ] T)
    (q : T → T → U →ₗ[ℝ] U →ₗ[ℝ] ℝ)
    {o : ι → ℝ} (near : ∀ᶠ u in 𝓝 o, ∀ x y t,
      A (1,u) (A (1,u) x y) t + q x y (1,u) (1,u) • t =
      A (1,u) x (A (1,u) y t) + q y t (1,u) (1,u) • x)
    (v w : U) (x y t : T) :
    A v (A w x y) t + A w (A v x y) t + (q x y v w + q x y w v) • t =
    A v x (A w y t) + A w x (A v y t) + (q y t v w + q y t w v) • x := by
  let F := LinearMap.mk₂ ℝ (fun b c : U =>
    A b (A c x y) t + q x y b c • t - (A b x (A c y t) + q y t b c • x))
    (by intros; simp only [map_add,LinearMap.add_apply,add_smul]; abel)
    (by intros; simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]; module)
    (by intros; simp only [map_add,LinearMap.add_apply,add_smul]; abel)
    (by intros; simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]; module)
  have h := local_quadratic F (near.mono fun _ e => sub_eq_zero.mpr (e x y t)) v w
  simp only [F,LinearMap.mk₂_apply] at h
  linear_combination (norm := module) h

#print axioms fiber_assoc
#print axioms mixed_assoc
end KiwiLean.R420.Origin
