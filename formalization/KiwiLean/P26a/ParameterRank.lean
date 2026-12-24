module

public import KiwiLean.P26a.CanonicalInput

public section

/-!
# Generic parameters restrict surjectively to every small face

Choose a column for each vertex of the face and specialize those columns
to the coordinate vectors. Generic rank then gives interpolation by the
five parameter forms. Every interpolating linear form vanishes in the
quotient.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Canonical

open MvPolynomial Matrix

variable {V F : Type*} [Field F] [Fintype V] {d : ℕ}

@[expose] def Interpolates (Δ : Complex V) (θ : Fin d → V → F) : Prop :=
  ∀ s, Δ.face s → ∀ y : V → F, ∃ c : Fin d → F, ∀ v ∈ s, ∑ i, θ i v * c i = y v

omit [Fintype V] in
theorem interpolate [DecidableEq V] {Δ : Complex V}
    (dim : ∀ s, Δ.face s → s.card ≤ 5) : Interpolates Δ (parameters V) := by
  intro s face y
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥s ≤ Fintype.card (Fin 5) by
      rw [Fintype.card_coe, Fintype.card_fin]; exact dim s face)
  let A := MvPolynomial (Fin 5 × V) ℚ
  let M : Matrix ↥s (Fin 5) A := Matrix.of fun v i => X (i, v.val)
  let p : Fin 5 × V → ℚ := fun x =>
    if h : x.2 ∈ s then (if e ⟨x.2,h⟩ = x.1 then 1 else 0) else 0
  let f := MvPolynomial.eval p
  let g := algebraMap A (ParameterField V)
  have pivot : (M.map f).submatrix id e = 1 := by
    ext v w
    simp [M, f, p, v.property, Matrix.one_apply]
  have low := rank_submatrix_le (M.map f) id e
  rw [pivot, Matrix.rank_one] at low
  have high := RankTransfer.rank_le M f g (IsFractionRing.injective _ _)
  have rank := le_antisymm (M.map g).rank_le_card_height (low.trans high)
  obtain ⟨c, hc⟩ := mulVec_surjective_iff_rank_eq_card.mpr rank (fun v => y v.val)
  exact ⟨c, fun v hv => congrFun hc ⟨v,hv⟩⟩

theorem parameter_zero (Δ : Complex V) (θ : Fin d → V → F) (i : Fin d) :
    ∑ v, θ i v • vertex Δ θ v = 0 := by
  have mem : form (θ i) ∈ Δ.reduced θ :=
    Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self i))
  have eq : project Δ θ (form (θ i)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr mem
  rw [form, map_sum] at eq
  simpa only [map_smul, vertex] using eq

theorem relation {Δ : Complex V} {θ : Fin d → V → F} (h : Interpolates Δ θ)
    {s : Finset V} (face : Δ.face s) (y : V → F) :
    ∃ b : V → F, (∀ v ∈ s, b v = y v) ∧ ∑ v, b v • vertex Δ θ v = 0 := by
  obtain ⟨c, hc⟩ := h s face y
  refine ⟨fun v => ∑ i, θ i v * c i, hc, ?_⟩
  simp only [Finset.sum_smul, mul_comm _ (c _), mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, parameter_zero, smul_zero, Finset.sum_const_zero]

#print axioms interpolate
#print axioms relation

end KiwiLean.P26a.FaceRing.Canonical
