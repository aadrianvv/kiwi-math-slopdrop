module

public import KiwiLean.R420.Given
public import KiwiLean.P26a.LinkReduction
import Mathlib.Tactic.FieldSimp

/-! # A normalized coordinate map to the vertex figure

A supporting row x is normalized to attain the value 1 at the apex.
Subtracting the apex value times x kills x. Dividing by 1−x restores
the constant row on the link. -/
public section
noncomputable section
namespace KiwiLean.R420.Figure
open P26a.FaceRing P26a.Koszul Module
set_option autoImplicit false

variable {V : Type*} {d : ℕ} {θ : Fin d → V → ℝ} {v : V}
local notation "B" => Submodule.span ℝ (Set.range (prepend 1 θ))
local notation "H" => Submodule.span ℝ (Set.range θ)

structure Peak (v : V) (x : V → ℝ) : Prop where
  apex : x v = 1
  lt : ∀ i, i ≠ v → x i < 1

theorem peak (z : Centered θ) {adj : V → V → Prop} (G : PolyGraph B adj)
    (diff : ∃ w, w ≠ v) : ∃ x ∈ H, Peak v x := by
  obtain ⟨b,hb,h⟩ := G.peak v
  obtain ⟨c,x,hx,rfl⟩ := Section.split hb
  have mx (i) (hi : i ≠ v) : x i < x v := by simpa using h i hi
  have pos : 0 < x v := by
    by_contra! e
    have ne := z _ ((H).neg_mem hx) (by
      intro i
      rw [Pi.neg_apply,neg_nonneg]
      by_cases eq : i = v
      · rwa [eq]
      exact (mx i eq).le.trans e)
    obtain ⟨w,hw⟩ := diff
    have f := mx w hw
    rw [neg_eq_zero.mp ne] at f
    exact (lt_irrefl _ f)
  refine ⟨(x v)⁻¹ • x,(H).smul_mem _ hx,?_,?_⟩
  · exact inv_mul_cancel₀ pos.ne'
  intro i hi
  change (x v)⁻¹ * x i < 1
  rw [inv_mul_lt_iff₀ pos,mul_one]
  exact mx i hi

variable [DecidableEq V] (Δ : Complex V) (v : V) (x : V → ℝ)

@[expose] def restrict : (V → ℝ) →ₗ[ℝ] (Δ.Neighbors v → ℝ) where
  toFun b i := (b i.val - b v * x i.val) / (1 - x i.val)
  map_add' := by intros; ext; simp only [Pi.add_apply,add_mul,add_sub_add_comm,add_div]
  map_smul' := by intros; ext; simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sub,mul_div_assoc,RingHom.id_apply]

variable {Δ v x} (pk : Peak v x)
include pk

theorem pos (i : Δ.Neighbors v) : 0 < 1 - x i.val := sub_pos.mpr (pk.lt _ i.property.1.symm)

theorem one (Δ : Complex V) : restrict Δ v x 1 = 1 := by
  ext i
  exact (by simpa only [restrict,LinearMap.coe_mk,AddHom.coe_mk,Pi.one_apply,one_mul]
    using div_self (pos pk i).ne')

theorem self (Δ : Complex V) : restrict Δ v x x = 0 := by
  ext
  simp [restrict,pk.apex]

variable (G : PolyGraph (Submodule.span ℝ (Set.range (prepend 1 θ))) (adjacent Δ))
    (hx : x ∈ Submodule.span ℝ (Set.range θ))
include G hx

theorem proportional {b : V → ℝ} (hb : b ∈ B) (h : restrict Δ v x b = 0) :
    b = b v • x := by
  apply sub_eq_zero.mp
  have m : b - b v • x ∈ B := (B).sub_mem hb ((B).smul_mem (b v) (Section.angular_le θ hx))
  apply G.star v _ m
  intro i hi
  by_cases e : v = i
  · rw [← e,Pi.sub_apply,Pi.smul_apply,pk.apex,smul_eq_mul,mul_one,sub_self]
  let w : Δ.Neighbors v := ⟨i,e,hi⟩
  exact (div_eq_zero_iff.mp (congrFun h w)).resolve_right (pos pk w).ne'

#print axioms proportional
end KiwiLean.R420.Figure
