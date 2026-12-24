import P3aNormalizeTranslation
import KiwiLean.P3aConstructive

namespace KiwiLean.P3a

variable {ι : Type*} [Fintype ι]

/-- Distinct powers of one common base, with exponent zero and a cyclic tiling. -/
def IsPositiveWeightTiling (w : ι → ℕ) : Prop :=
  ∃ (b : ℕ) (B : Finset ℕ), 1 < b ∧ 0 ∈ B ∧ TilesFiniteCyclic B ∧
    ∃ e : ι ≃ B, ∀ i, w i = b ^ (e i).val

theorem positive_weights_iff_of_normalized_necessity {w : ι → ℕ}
    (hNec : ∀ (A : Set ℕ), 0 ∈ A → ∀ N c : ℕ, 0 < c →
      (∀ n ≥ N, repCount w A n = c) → IsPositiveWeightTiling w) :
    (∃ c > 0, Achieves w c) ↔ IsPositiveWeightTiling w := by
  constructor
  · intro h
    obtain ⟨c,hc,A,hInf,_,N,hcount⟩ := h
    obtain ⟨B,hzero,hB⟩ := normalized_eventual_counts_translate hInf.nonempty hcount
    exact hNec B hzero N c hc hB
  · rintro ⟨b,B,hb,hzero,ht,e,hw⟩
    exact positive_weights_sufficiency hb hzero ht e w hw

theorem isPositiveWeightTiling_of_index_map {w : ι → ℕ} {b : ℕ} (hb : 1 < b)
    (k : ι → ℕ) (hinj : Function.Injective k) (hzero : 0 ∈ Finset.univ.image k)
    (ht : TilesFiniteCyclic (Finset.univ.image k)) (hw : ∀ i, w i = b ^ k i) :
    IsPositiveWeightTiling w := by
  classical
  let f : ι → (Finset.univ.image k : Finset ℕ) :=
    fun i => ⟨k i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => hinj (congrArg Subtype.val h), ?_⟩
    intro x
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp x.property
    exact ⟨i, Subtype.ext hi⟩
  let e := Equiv.ofBijective f hf
  exact ⟨b,Finset.univ.image k,hb,hzero,ht,e,hw⟩

#print axioms positive_weights_iff_of_normalized_necessity
#print axioms isPositiveWeightTiling_of_index_map
end KiwiLean.P3a
