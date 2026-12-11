module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedGenericShift

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {V F I J : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable def tiedSpan (a : I → V →ₗ[ℝ] ℝ) (s : Finset I) : Submodule ℝ (V →ₗ[ℝ] ℝ) :=
  Submodule.span ℝ (a '' (s : Set I))

theorem tiedSpan_annihilate (a : I → V →ₗ[ℝ] ℝ) (s : Finset I) (x : V)
    (hx : ∀ i∈s, a i x=0) {P : V →ₗ[ℝ] ℝ} (hP : P∈tiedSpan a s) : P x=0 := by
  let e : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ := ⟨⟨fun f => f x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have K : tiedSpan a s ≤ e.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact hx i hi
  exact K hP

theorem simultaneous_transverse_shift [Fintype F] [Fintype I] [Fintype J]
    (a : F → I → V →ₗ[ℝ] ℝ) (b : F → J → V →ₗ[ℝ] ℝ) :
    ∃ c : V, ∀ k s t x, (∀ i∈s, a k i x=0) → (∀ j∈t, b k j (x-c)=0) →
      Disjoint (tiedSpan (a k) s) (tiedSpan (b k) t) := by
  let Q := F × Finset I × Finset J
  let U (q : Q) := tiedSpan (a q.1) q.2.1
  let W (q : Q) := tiedSpan (b q.1) q.2.2
  have choice (q : Q) (h : ¬Disjoint (U q) (W q)) :
      ∃ L : V →ₗ[ℝ] ℝ, L ∈ U q ∧ L ∈ W q ∧ L≠0 := by
    by_contra! H
    exact h (Submodule.disjoint_def.mpr H)
  let S : Finset Q := Finset.univ.filter (fun q => ¬Disjoint (U q) (W q))
  let p (q : ↥S) : V →ₗ[ℝ] ℝ := Classical.choose (choice q.val (Finset.mem_filter.mp q.property).2)
  have Spec (q : ↥S) : p q ∈ U q.val ∧ p q ∈ W q.val ∧ p q ≠ 0 :=
    Classical.choose_spec (choice q.val (Finset.mem_filter.mp q.property).2)
  let T := Finset.univ.image p
  have hT : 0 ∉ T := by
    intro H
    obtain ⟨q,_,hq⟩ := Finset.mem_image.mp H
    exact (Spec q).2.2 hq
  obtain ⟨c,hc⟩ := avoid_finite_linear_zeroes T hT
  refine ⟨c,fun k s t x hx hy => ?_⟩
  by_contra H
  let q : ↥S := ⟨(k,s,t),Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩⟩
  have f₁ := tiedSpan_annihilate (a k) s x hx (Spec q).1
  have f₂ := tiedSpan_annihilate (b k) t (x-c) hy (Spec q).2.1
  rw [map_sub] at f₂
  exact hc _ (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩) (by linarith)

#print axioms simultaneous_transverse_shift
end KiwiLean.Speyer.Structure.Cells
