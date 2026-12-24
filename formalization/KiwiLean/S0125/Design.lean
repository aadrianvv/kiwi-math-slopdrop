module

public import KiwiLean.S0125.Flow
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

namespace KiwiLean.S0125

open scoped BigOperators

noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V]

abbrev BlockSubtype (blocks : Finset (Finset V)) := {B // B ∈ blocks}

def incidenceMap (blocks : Finset (Finset V)) :
    (BlockSubtype blocks → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun f v := ∑ B : BlockSubtype blocks, if v ∈ B.1 then f B else 0
  map_add' f g := by
    classical
    funext v
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro B _
    split_ifs <;> simp
  map_smul' c f := by
    classical
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B _
    split_ifs <;> simp

omit [Fintype V] in
lemma incidenceMap_apply (blocks : Finset (Finset V)) (f : BlockSubtype blocks → ℚ) (v : V) :
    incidenceMap blocks f v = ∑ B ∈ blocks, if v ∈ B then
      (if h : B ∈ blocks then f ⟨B, h⟩ else 0) else 0 := by
  classical
  rw [incidenceMap]
  symm
  calc
    (∑ B ∈ blocks, if v ∈ B then (if h : B ∈ blocks then f ⟨B, h⟩ else 0) else 0) =
        ∑ B : BlockSubtype blocks, if v ∈ B.1 then
          (if h : B.1 ∈ blocks then f ⟨B.1, h⟩ else 0) else 0 :=
      Finset.sum_subtype blocks (fun _ ↦ Iff.rfl) _
    _ = ∑ B : BlockSubtype blocks, if v ∈ B.1 then f B else 0 := by
      apply Finset.sum_congr rfl
      intro B _
      simp [B.property]

lemma zeroSumFlow_extend_iff (blocks : Finset (Finset V)) (f : BlockSubtype blocks → ℚ) :
    ZeroSumFlow blocks (fun B ↦ if h : B ∈ blocks then f ⟨B, h⟩ else 0) ↔
      incidenceMap blocks f = 0 := by
  constructor
  · intro hf
    funext v
    rw [incidenceMap_apply]
    exact hf v
  · intro hf
    unfold ZeroSumFlow
    intro v
    rw [← incidenceMap_apply]
    exact congrFun hf v

lemma exists_nowhereZero_rationalFlow_of_coordinate_nontrivial
    (blocks : Finset (Finset V))
    (h : ∀ B : BlockSubtype blocks, ∃ f : BlockSubtype blocks → ℚ,
      incidenceMap blocks f = 0 ∧ f B ≠ 0) :
    ∃ f : BlockSubtype blocks → ℚ, incidenceMap blocks f = 0 ∧ ∀ B, f B ≠ 0 := by
  classical
  let p := LinearMap.ker (incidenceMap blocks)
  let coords : BlockSubtype blocks → Module.Dual ℚ (BlockSubtype blocks → ℚ) :=
    fun B ↦ {
      toFun := fun f ↦ f B
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
    }
  have hc : ∀ B, ∃ f ∈ p, coords B f ≠ 0 := by
    intro B
    obtain ⟨f, hf0, hfB⟩ := h B
    exact ⟨f, by simpa [p, LinearMap.mem_ker] using hf0, by simpa [coords] using hfB⟩
  obtain ⟨f, hf, hfne⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists p coords hc
  exact ⟨f, by simpa [p, LinearMap.mem_ker] using hf, by simpa [coords] using hfne⟩

def denominatorProduct (blocks : Finset (Finset V)) (f : BlockSubtype blocks → ℚ) : ℕ :=
  ∏ B, (f B).den

def integerScale (blocks : Finset (Finset V)) (f : BlockSubtype blocks → ℚ)
    (B : BlockSubtype blocks) : ℤ :=
  (f B).num * ((denominatorProduct blocks f / (f B).den : ℕ) : ℤ)

omit [DecidableEq V] [Fintype V] in
lemma denominatorProduct_pos (blocks : Finset (Finset V)) (f : BlockSubtype blocks → ℚ) :
    0 < denominatorProduct blocks f := by
  classical
  exact Finset.prod_pos fun B _ ↦ Rat.den_pos (f B)

omit [DecidableEq V] [Fintype V] in
lemma den_dvd_denominatorProduct (blocks : Finset (Finset V)) (f : BlockSubtype blocks → ℚ)
    (B : BlockSubtype blocks) : (f B).den ∣ denominatorProduct blocks f := by
  classical
  exact Finset.dvd_prod_of_mem (fun C ↦ (f C).den) (Finset.mem_univ B)

omit [DecidableEq V] [Fintype V] in
lemma cast_integerScale (blocks : Finset (Finset V)) (f : BlockSubtype blocks → ℚ)
    (B : BlockSubtype blocks) :
    (integerScale blocks f B : ℚ) = (denominatorProduct blocks f : ℚ) * f B := by
  have hfactorNat := Nat.mul_div_cancel' (den_dvd_denominatorProduct blocks f B)
  have hfactor : ((f B).den : ℚ) *
      ((denominatorProduct blocks f / (f B).den : ℕ) : ℚ) =
        (denominatorProduct blocks f : ℚ) := by exact_mod_cast hfactorNat
  rw [integerScale]
  push_cast
  calc
    ((f B).num : ℚ) * ((denominatorProduct blocks f / (f B).den : ℕ) : ℚ) =
        (f B).num * ((denominatorProduct blocks f : ℚ) / (f B).den) := by
      rw [← hfactor]
      field_simp [Rat.den_ne_zero (f B)]
    _ = (denominatorProduct blocks f : ℚ) * ((f B).num / (f B).den) := by ring
    _ = (denominatorProduct blocks f : ℚ) * f B := by rw [Rat.num_div_den]

omit [DecidableEq V] [Fintype V] in
lemma integerScale_ne_zero (blocks : Finset (Finset V)) (f : BlockSubtype blocks → ℚ)
    (B : BlockSubtype blocks) (hB : f B ≠ 0) : integerScale blocks f B ≠ 0 := by
  intro hzero
  have hcast := cast_integerScale blocks f B
  rw [hzero, Int.cast_zero] at hcast
  have hD : (denominatorProduct blocks f : ℚ) ≠ 0 := by
    exact_mod_cast (denominatorProduct_pos blocks f).ne'
  exact (mul_ne_zero hD hB) hcast.symm

lemma zeroSumFlow_integerScale (blocks : Finset (Finset V)) (f : BlockSubtype blocks → ℚ)
    (hf : incidenceMap blocks f = 0) :
    ZeroSumFlow blocks (fun B ↦ if h : B ∈ blocks then integerScale blocks f ⟨B, h⟩ else 0) := by
  classical
  have hmap := (incidenceMap blocks).map_smul (denominatorProduct blocks f : ℚ) f
  rw [hf, smul_zero] at hmap
  have hscale : incidenceMap blocks
      (fun B ↦ (denominatorProduct blocks f : ℚ) * f B) = 0 := by
    simpa only [Pi.smul_def, smul_eq_mul] using hmap
  have hr := (zeroSumFlow_extend_iff blocks
    (fun B ↦ (denominatorProduct blocks f : ℚ) * f B)).mpr hscale
  unfold ZeroSumFlow
  intro v
  apply Int.cast_injective (α := ℚ)
  calc
    ((∑ B ∈ blocks, if v ∈ B then
        (if h : B ∈ blocks then integerScale blocks f ⟨B, h⟩ else 0) else 0 : ℤ) : ℚ) =
        ∑ B ∈ blocks, if v ∈ B then
          (if h : B ∈ blocks then (denominatorProduct blocks f : ℚ) * f ⟨B, h⟩ else 0) else 0 := by
      push_cast
      apply Finset.sum_congr rfl
      intro B hB
      split_ifs <;> simp [cast_integerScale]
    _ = 0 := hr v

lemma exists_nowhereZero_integralFlow_of_coordinate_nontrivial
    (blocks : Finset (Finset V))
    (h : ∀ B : BlockSubtype blocks, ∃ f : BlockSubtype blocks → ℚ,
      incidenceMap blocks f = 0 ∧ f B ≠ 0) :
    ∃ g : Finset V → ℤ, ZeroSumFlow blocks g ∧ ∀ B ∈ blocks, g B ≠ 0 := by
  classical
  obtain ⟨f, hf0, hfne⟩ := exists_nowhereZero_rationalFlow_of_coordinate_nontrivial blocks h
  let g : Finset V → ℤ := fun B ↦
    if hB : B ∈ blocks then integerScale blocks f ⟨B, hB⟩ else 0
  refine ⟨g, zeroSumFlow_integerScale blocks f hf0, ?_⟩
  intro B hB
  dsimp [g]
  rw [dite_eq_left hB]
  exact integerScale_ne_zero blocks f ⟨B, hB⟩ (hfne ⟨B, hB⟩)

end

end KiwiLean.S0125
