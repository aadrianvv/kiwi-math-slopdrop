module

public import KiwiLean.SpeyerP2bcSupport.P2bBoundedObjectives

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {V I : Type*} [AddCommGroup V] [Module ℝ V] [Fintype I]

def InNormalCone (a : I → V →ₗ[ℝ] ℝ) (J : Finset I) (q : V →ₗ[ℝ] ℝ) : Prop :=
  ∃ c : J → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ d, q d = ∑ i : J, c i * a i d

omit [Fintype I] in
theorem in_normal_cone_weakening (a : I → V →ₗ[ℝ] ℝ)
    {A B : Finset I} (h : A⊆B) {q : V →ₗ[ℝ] ℝ} :
    InNormalCone a A q → InNormalCone a B q := by
  classical
  rintro ⟨c,hc,eq⟩
  let d (i : B) : ℝ := if hi : i.val ∈ A then c ⟨i.val,hi⟩ else 0
  refine ⟨d,fun i=>by unfold d; split <;> simp [hc],?_⟩
  intro v
  rw [eq v]
  let e : A ↪ B := ⟨fun i=>⟨i.val,h i.property⟩,fun i j he=>Subtype.ext (congrArg (fun x : B => x.val) he)⟩
  calc
    _ = ∑ j : A, d (e j) * a (e j) v := by
      apply Finset.sum_congr rfl
      intro i _
      have hi : (e i).val ∈ A := i.property
      rw [show d (e i) = c i by exact dite_eq_left hi]
      rfl
    _ = ∑ j ∈ (Finset.univ : Finset A).map e, d j * a j v := by
      rw [Finset.sum_map]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have H : j.val ∉ A := by
        intro hx
        exact hj (Finset.mem_map.mpr ⟨⟨j.val,hx⟩,Finset.mem_univ _,rfl⟩)
      simp [d,H]

theorem boxed_normal_euler [DecidableEq I] {X : Type*} [Fintype X] (a : I → V →ₗ[ℝ] ℝ)
    (b : I → ℝ) (full : ∀ d, (∀ i, a i d = 0) → d=0)
    (nonempty : ∃ p, HalfspaceFeasible a b p)
    (surj : ∀ p, HalfspaceFeasible a b p →
      Function.Surjective (activeEval a (activeConstraints a b p)))
    (p : X → V) (w : X → ℤ) (hp : ∀ x, HalfspaceFeasible a b (p x))
    -- Euler mass of a supported face computed by clipping all cells to one box.
    (mass : ∀ J : Finset I, (∃ z, HalfspaceFeasible a b z ∧ J ⊆ activeConstraints a b z) →
      (∑ x, if J ⊆ activeConstraints a b (p x) then w x else 0) = 1)
    (q : V →ₗ[ℝ] ℝ) :
    (∑ x, if InNormalCone a (activeConstraints a b (p x)) q then w x else 0) =
      if InNormalCone a Finset.univ q then 1 else 0 := by
  by_cases h : InNormalCone a Finset.univ q
  · rw [ite_eq_left h]
    obtain ⟨c,hc,he⟩ := h
    have hu : ∀ z, HalfspaceFeasible a b z → q z ≤ ∑ i : (Finset.univ : Finset I), c i * b i := by
      intro z hz
      rw [he z]
      exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hz i) (hc i))
    obtain ⟨z,hz,max⟩ := bounded_objective_attains a b full q _ hu nonempty
    have zcone := (active_normals_characterize_maximum a b z hz _ (mem_activeConstraints a b z)
      (surj z hz) q).mp max
    obtain ⟨t,ht,eq⟩ := zcone
    let J := ((Finset.univ : Finset (activeConstraints a b z)).filter (fun i => 0<t i)).image Subtype.val
    have sub : J ⊆ activeConstraints a b z := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact j.property
    rw [← mass J ⟨z,hz,sub⟩]
    apply Finset.sum_congr rfl
    intro x _
    have H₁ : InNormalCone a (activeConstraints a b (p x)) q ↔ q (p x) = q z := by
      change (∃ c : (activeConstraints a b (p x)) → ℝ, (∀ i, 0 ≤ c i) ∧
        ∀ d, q d = ∑ i : activeConstraints a b (p x), c i * a i d) ↔ _
      rw [← active_normals_characterize_maximum a b (p x) (hp x) _
        (mem_activeConstraints a b (p x)) (surj (p x) (hp x)) q]
      exact ⟨fun hm => le_antisymm (max _ (hp x)) (hm _ hz),
        fun E u hu => E.symm ▸ max u hu⟩
    rw [H₁, maximizing_face_of_positive_support a b q z (p x) (hp x) _
      (fun i hi => (mem_activeConstraints a b z i).mp hi) t ht eq]
    have H₂ : (∀ i : activeConstraints a b z, 0 < t i → a i (p x) = b i) ↔
        J ⊆ activeConstraints a b (p x) := by
      constructor
      · intro H i hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        exact (mem_activeConstraints a b (p x) j).mpr (H j (Finset.mem_filter.mp hj).2)
      · intro H i hi
        exact (mem_activeConstraints a b (p x) i).mp (H
          (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩))
    simp only [H₂]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right (fun k => h (in_normal_cone_weakening a (Finset.subset_univ _) k))

#print axioms boxed_normal_euler
end KiwiLean.Speyer.Structure.Cells
