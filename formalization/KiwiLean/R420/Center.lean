module

public import KiwiLean.R420.Exclusion

public section

/-! # Centered parameter rows of a simplicial polytope

An interior origin is characterized by the absence of a nonzero
nonnegative linear row. On a proper face, the exposing affine row
therefore has a nonzero constant coefficient, so all affine rows
on that face can be represented by linear ones.
-/
noncomputable section
namespace KiwiLean.R420
open Module P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul
set_option autoImplicit false

variable {V : Type*} {d : ℕ} (θ : Fin d → V → ℝ)

@[expose] def Centered := ∀ b ∈ Submodule.span ℝ (Set.range θ), (∀ i, 0 ≤ b i) → b = 0

namespace Section

theorem affineRows : Submodule.span ℝ (Set.range (prepend 1 θ)) =
    ℝ ∙ (1 : V → ℝ) ⊔ Submodule.span ℝ (Set.range θ) := by
  have eq : Set.range (prepend 1 θ) = insert 1 (Set.range θ) := by
    ext b
    simp only [Set.mem_range,Fin.exists_fin_succ,prepend_zero,prepend_succ,
      Set.mem_insert_iff,eq_comm]
  rw [eq,Submodule.span_insert]

theorem angular_le : Submodule.span ℝ (Set.range θ) ≤
    Submodule.span ℝ (Set.range (prepend 1 θ)) := by
  rw [affineRows]
  exact le_sup_right

theorem one_mem : (1 : V → ℝ) ∈ Submodule.span ℝ (Set.range (prepend 1 θ)) :=
  Submodule.subset_span ⟨0,prepend_zero ..⟩

variable {θ} {Δ : Complex V}
local notation "B" => Submodule.span ℝ (Set.range (prepend 1 θ))
local notation "H" => Submodule.span ℝ (Set.range θ)

theorem split {b : V → ℝ} (hb : b ∈ B) :
    ∃ c : ℝ, ∃ a ∈ H, b = c • (1 : V → ℝ) + a := by
  rw [affineRows] at hb
  obtain ⟨u,hu,a,ha,rfl⟩ := Submodule.mem_sup.mp hb
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
  exact ⟨_,_,ha,rfl⟩

theorem dim [Fintype V] (full : finrank ℝ B = d+1) : finrank ℝ H = d := by
  let L := ℝ ∙ (1 : V → ℝ)
  have a : finrank ℝ L ≤ 1 := by
    simpa [L] using (finrank_span_le_card (R:=ℝ) ({1} : Set (V → ℝ)))
  have b : finrank ℝ H ≤ d := by simpa only [Fintype.card_fin,Set.finrank] using finrank_range_le_card (R:=ℝ) θ
  rw [affineRows] at full
  have t := Submodule.finrank_sup_add_finrank_inf_eq L H
  change finrank ℝ ↥(L ⊔ H : Submodule ℝ (V → ℝ)) = _ at full
  omega

variable (p : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 θ)))) (z : Centered θ)
    {s : Finset V} (face : Δ.face s)
include p z face

private theorem constant_on_face : ∃ a ∈ H, ∀ i ∈ s, a i = 1 := by
  obtain ⟨f,hf,nonneg,⟨j,hj⟩,eq⟩ := (p s).mp face
  obtain ⟨c,a,ha,rfl⟩ := split hf
  have cn : c ≠ 0 := by
    rintro rfl
    simp only [zero_smul,zero_add] at nonneg hj
    exact hj.ne' (congrFun (z _ ha nonneg) _)
  refine ⟨(-c)⁻¹ • a,Submodule.smul_mem _ _ ha,?_⟩
  intro i hi
  have v := (eq i).mp hi
  rw [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at v
  rw [Pi.smul_apply,eq_neg_of_add_eq_zero_right v,smul_eq_mul,inv_mul_cancel₀ (neg_ne_zero.mpr cn)]

private theorem represent_on_face {b : V → ℝ} (hb : b ∈ B) :
    ∃ a ∈ H, ∀ i ∈ s, a i = b i := by
  obtain ⟨f,hf,one⟩ := constant_on_face p z face
  obtain ⟨c,u,hu,rfl⟩ := split hb
  refine ⟨c • f + u,Submodule.add_mem _ (Submodule.smul_mem _ _ hf) hu,?_⟩
  intro i hi
  rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,one _ hi,Pi.one_apply]

omit face in
theorem interpolate [Fintype V] : Interpolates Δ θ := by
  classical
  intro s face y
  have single (v : s) : ∃ a ∈ H, ∀ i ∈ s, a i = if i = v.val then 1 else 0 := by
    obtain ⟨f,hf,_,_,zero⟩ := (p _).mp (Δ.down (Finset.erase_subset v.val s) face)
    have ne : f v.val ≠ 0 := by simpa using not_congr (zero v.val).symm
    obtain ⟨a,ha,eq⟩ := represent_on_face p z face hf
    refine ⟨(f v.val)⁻¹ • a,Submodule.smul_mem _ _ ha,?_⟩
    intro i hi
    rw [Pi.smul_apply,smul_eq_mul,eq _ hi]
    split
    · subst i; exact inv_mul_cancel₀ ne
    · rename_i h
      rw [(zero _).mp (Finset.mem_erase.mpr ⟨h,hi⟩),mul_zero]
  choose a ha eq using single
  have mem : ∑ v : s, y v.val • a v ∈ H := Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (ha i))
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
  refine ⟨c,fun i hi => ?_⟩
  have val := congrFun hc i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eq _ _ hi,mul_ite,mul_one,mul_zero] at val
  rw [Finset.sum_eq_single (⟨i,hi⟩ : s)] at val
  · simp only [↓reduceIte] at val
    exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans val
  · intro j _ ne
    exact ite_eq_right (fun e => ne (Subtype.ext e.symm))
  simp

end Section

#print axioms Section.interpolate
end KiwiLean.R420
