module

public import KiwiLean.P26a.ParameterRank

public section

/-!
# Squarefree spanning in the Artinian reduction

To multiply a face monomial by a repeated variable, interpolate a
parameter relation that isolates this variable on the face. The other
terms then introduce new vertices. This proves spanning degree by degree,
finite dimensionality, and vanishing in degrees above the dimension
parameter.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Canonical

noncomputable section

open MvPolynomial

variable {V F : Type*} [Field F] [Fintype V] {d : ℕ} (Δ : Complex V) (θ : Fin d → V → F)

@[expose] def square (s : Finset V) : Ring Δ θ := ∏ i ∈ s, vertex Δ θ i

@[expose] def faces (k : ℕ) : Submodule F (Ring Δ θ) :=
  Submodule.span F (square Δ θ '' {s | s.card = k})

variable {Δ θ}

theorem nonface_zero {s : Finset V} (bad : ¬ Δ.face s) : square Δ θ s = 0 := by
  have mem : mon F s ∈ Δ.reduced θ :=
    Submodule.mem_sup_left (Ideal.subset_span ⟨s, bad, rfl⟩)
  have he : project Δ θ (mon F s) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr mem
  rw [mon, map_prod] at he
  exact he

theorem new_vertex {s : Finset V} {v : V} (hv : v ∉ s) :
    square Δ θ s * vertex Δ θ v ∈ faces Δ θ (s.card+1) := by
  classical
  apply Submodule.subset_span
  exact ⟨insert v s, Finset.card_insert_of_notMem hv, by rw [square, Finset.prod_insert hv, mul_comm]; rfl⟩

theorem multiply_vertex (h : Interpolates Δ θ) (s : Finset V) (v : V) :
    square Δ θ s * vertex Δ θ v ∈ faces Δ θ (s.card+1) := by
  classical
  by_cases hv : v ∈ s
  · by_cases face : Δ.face s
    · obtain ⟨b, hb, eq⟩ := relation h face (fun w => if w = v then 1 else 0)
      have zero := congrArg (square Δ θ s * ·) eq
      rw [mul_zero, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), hb v hv,
        ite_eq_left rfl, one_smul, add_eq_zero_iff_eq_neg] at zero
      rw [zero]
      apply Submodule.neg_mem
      apply Submodule.sum_mem
      intro w hw
      by_cases hw' : w ∈ s
      · rw [hb w hw', ite_eq_right (Finset.mem_erase.mp hw).1, zero_smul, mul_zero]
        exact Submodule.zero_mem _
      · rw [mul_smul_comm]
        exact Submodule.smul_mem _ _ (new_vertex hw')
    · rw [nonface_zero face, zero_mul]
      exact Submodule.zero_mem _
  · exact new_vertex hv

theorem power_le_faces (h : Interpolates Δ θ) (k : ℕ) : linear Δ θ ^ k ≤ faces Δ θ k := by
  induction k with
  | zero =>
    erw [pow_zero (linear Δ θ), Submodule.one_le]
    exact Submodule.subset_span ⟨∅, rfl, by simp [square]⟩
  | succ k ih =>
    erw [pow_succ (linear Δ θ) k]
    apply Submodule.mul_le.mpr
    intro x hx y hy
    have mem := ih hx
    clear hx
    induction mem using Submodule.span_induction with
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
    | smul a b _ hb => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hb
    | mem a ha =>
      obtain ⟨s, hs, rfl⟩ := ha
      change s.card = k at hs
      induction hy using Submodule.span_induction with
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
      | smul a b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
      | mem b hb =>
        obtain ⟨v, rfl⟩ := hb
        rw [← hs]
        exact multiply_vertex h s v

theorem finite (h : Interpolates Δ θ) : FiniteDimensional F (Ring Δ θ) := by
  classical
  let W := Submodule.span F (Set.range (square Δ θ))
  have whole (x : Ring Δ θ) : x ∈ W := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective F (Δ.reduced θ) x
    change project Δ θ p ∈ W
    rw [← sum_homogeneousComponent p, map_sum]
    apply Submodule.sum_mem
    intro k _
    have incl : faces Δ θ k ≤ W := Submodule.span_mono (Set.image_subset_range _ _)
    apply incl
    apply power_le_faces h
    rw [← component]
    exact ⟨_, homogeneousComponent_mem k p, rfl⟩
  have : Module.Finite F W := Module.Finite.span_of_finite F (Set.finite_range _)
  exact Module.Finite.of_surjective W.subtype (fun x => ⟨⟨x, whole x⟩, rfl⟩)

theorem above (h : Interpolates Δ θ) (dim : ∀ s, Δ.face s → s.card ≤ d)
    {k : ℕ} (hk : d < k) : linear Δ θ ^ k = ⊥ := by
  apply bot_unique
  apply (power_le_faces h k).trans
  apply Submodule.span_le.mpr
  rintro _ ⟨s, hs, rfl⟩
  change square Δ θ s = 0
  exact nonface_zero (fun face => hk.not_ge ((show s.card = k from hs) ▸ dim _ face))

#print axioms power_le_faces
#print axioms finite
#print axioms above

end
end KiwiLean.P26a.FaceRing.Canonical
