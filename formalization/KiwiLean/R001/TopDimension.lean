import KiwiLean.R001.TopIndex
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The top box has the full affine dimension of the fiber coordinates. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set
noncomputable section

theorem wedgeTop_finrank (n i a p k : ℕ) (hk : 0 < k) :
    Module.finrank ℝ (affineSpan ℝ (wedgeTop n i a p k)).direction = i := by
  let V := Fin i → ℝ
  let W := WedgeAxis n i → ℝ
  let L : V →ₗ[ℝ] W :=
    { toFun := fun v ↦ Sum.elim (fun _ ↦ 0) (fun u ↦ u.elim 0 v)
      map_add' := by intro x y; ext j; rcases j with j | (j | j) <;> simp [W,V,Pi.add_apply]
      map_smul' := by
        intro r x
        funext j
        rcases j with j | (j | j)
        · change (0:ℝ) = r*0; simp
        · change (0:ℝ) = r*0; simp
        · rfl }
  let o : W := Sum.elim (fun _ ↦ 0) (fun u ↦ u.elim ((a:ℝ)*k/p) (fun _ ↦ 0))
  let f : V →ᵃ[ℝ] W :=
    { toFun := fun v ↦ L v + o
      linear := L
      map_vadd' := by
        intro x v
        change L (v+x)+o = L v+(L x+o)
        rw [map_add,add_assoc] }
  have inj : Function.Injective L := by
    intro x y h
    funext j
    exact congrFun h (.inr (some j))
  let C : Set V := univ.pi (fun _ ↦ Icc 0 (k:ℝ))
  have pos : 0 < (k:ℝ) := by exact_mod_cast hk
  have he : f '' C = wedgeTop n i a p k := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      change ∀ j ∈ (univ : Set (Fin i)), v j ∈ Icc 0 (k:ℝ) at hv
      refine ⟨fun j ↦ ?_,?_,fun j ↦ ?_⟩
      · change (0:ℝ)+0=0; simp
      · change (0:ℝ)+(a:ℝ)*k/p=(a:ℝ)*k/p; simp
      · change v j + 0 ∈ Icc 0 (k:ℝ)
        simpa using hv j (mem_univ _)
    · intro hx
      refine ⟨fun j ↦ x (.inr (some j)),fun j _ ↦ hx.2.2 j,?_⟩
      funext j
      rcases j with j | (j | j)
      · change (0:ℝ)+0=x (.inl j); simp [hx.1 j]
      · change (0:ℝ)+(a:ℝ)*k/p=x (.inr none); simp [hx.2.1]
      · change x (.inr (some j)) + 0 = x (.inr (some j)); simp
  let U : Set V := univ.pi (fun _ ↦ Ioo 0 (k:ℝ))
  have hU : IsOpen U := isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)
  have hn : U.Nonempty := ⟨fun _ ↦ (k:ℝ)/2,fun _ _ ↦ ⟨by linarith,by linarith⟩⟩
  have hUC : U ⊆ C := fun _ h _ j ↦ Ioo_subset_Icc_self (h _ j)
  have hC : affineSpan ℝ C = ⊤ := top_unique ((hU.affineSpan_eq_top hn) ▸ affineSpan_mono ℝ hUC)
  rw [← he,← AffineSubspace.map_span f,hC,AffineSubspace.map_direction,AffineSubspace.direction_top]
  change Module.finrank ℝ (Submodule.map L ⊤) = i
  rw [Submodule.map_top]
  exact ((LinearEquiv.ofInjective L inj).finrank_eq.symm).trans (by simp [V])

#print axioms wedgeTop_finrank
end
end KiwiLean.R001
