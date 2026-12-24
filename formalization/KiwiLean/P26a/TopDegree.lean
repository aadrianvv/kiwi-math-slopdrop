module

public import KiwiLean.P26a.Squarefree
public import KiwiLean.P26a.FacetPropagation

public section

/-!
# The dimension of the top homogeneous piece

Multiplying a ridge monomial by a suitable parameter relates its two
incident facets. Thus any one facet monomial spans all facets by the
mod-two top-cycle argument. The absence of lower socle elements then
ensures the degree-five piece has dimension exactly one.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Canonical

open Module MvPolynomial

variable {V F : Type*} [Field F] [Fintype V] {d : ℕ} {Δ : Complex V} {θ : Fin d → V → F}

theorem nontrivial (Δ : Complex V) (θ : Fin d → V → F) : Nontrivial (Ring Δ θ) := by
  classical
  have le : Δ.reduced θ ≤ RingHom.ker (constantCoeff : MvPolynomial V F →+* F) := by
    apply sup_le
    · apply Complex.ideal_le
      intro s hs
      have ne : s ≠ ∅ := fun eq => hs.1 (eq.symm ▸ Δ.empty)
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ne
      rw [RingHom.mem_ker, mon, map_prod]
      exact Finset.prod_eq_zero hi (constantCoeff_X _ _)
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker, form, constantCoeff_smul]
  apply Ideal.Quotient.nontrivial_iff.mpr
  intro eq
  have mem := le (show (1 : MvPolynomial V F) ∈ Δ.reduced θ by rw [eq]; exact Submodule.mem_top)
  exact one_ne_zero ((map_one _).symm.trans (RingHom.mem_ker.mp mem))

theorem nonzero_power {A : Type*} [CommRing A] [Algebra F A] [Nontrivial A]
    {U : Submodule F A} (h : NoLowerSocle U) {k : ℕ} (hk : k ≤ 5) : U ^ k ≠ ⊥ := by
  induction k with
  | zero =>
    rw [pow_zero]
    intro eq
    have mem : (1 : A) ∈ (1 : Submodule F A) := Submodule.one_le.mp le_rfl
    rw [eq] at mem
    exact one_ne_zero mem
  | succ k ih =>
    intro eq
    apply ih (by omega)
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply h k (by omega) x hx
    intro y hy
    have mem : x*y ∈ U ^ (k+1) := by rw [pow_succ]; exact Submodule.mul_mem_mul hx hy
    rw [eq] at mem
    exact mem

variable [DecidableEq V]

private theorem insert_square {s : Finset V} {z : V} (hz : z ∉ s) :
    square Δ θ s * vertex Δ θ z = square Δ θ (insert z s) := by
  rw [square, square, Finset.prod_insert hz, mul_comm]

theorem closed (interp : Interpolates Δ θ) (W : Submodule F (Ring Δ θ)) :
    Δ.ClosedAcross d (fun s => square Δ θ s ∈ W) := by
  intro r _ _ a b ne all mem
  have hb := (all b).mpr (Or.inr rfl)
  obtain ⟨c, hc, eq⟩ := relation interp hb.2 (fun z => if z = b then 1 else 0)
  have zero := congrArg (square Δ θ r * ·) eq
  rw [mul_zero, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ b),
    hc b (Finset.mem_insert_self _ _), ite_eq_left rfl, one_smul,
    add_eq_zero_iff_eq_neg, insert_square hb.1] at zero
  rw [zero]
  apply W.neg_mem
  apply W.sum_mem
  intro z hz
  have zb := (Finset.mem_erase.mp hz).1
  by_cases zr : z ∈ r
  · rw [hc z (Finset.mem_insert_of_mem zr), ite_eq_right zb, zero_smul, mul_zero]
    exact W.zero_mem
  rw [mul_smul_comm, insert_square zr]
  apply W.smul_mem
  by_cases face : Δ.face (insert z r)
  · rwa [((all z).mp ⟨zr,face⟩).resolve_right zb]
  · rw [nonface_zero face]
    exact W.zero_mem

theorem top_span (h : Complex.HomologySphere d Δ) (interp : Interpolates Δ θ) :
    ∃ x : Ring Δ θ, linear Δ θ ^ d ≤ Submodule.span F {x} := by
  obtain ⟨z,⟨⟨s,hs⟩,chain,_⟩,_⟩ := h.homology.top
  obtain ⟨face,card⟩ := chain s hs
  refine ⟨square Δ θ s, (power_le_faces interp d).trans ?_⟩
  let W := Submodule.span F {square Δ θ s}
  have start : square Δ θ s ∈ W := Submodule.subset_span (Set.mem_singleton _)
  apply Submodule.span_le.mpr
  rintro _ ⟨t, ht, rfl⟩
  by_cases ft : Δ.face t
  · exact h.propagate (closed interp W) face card start t ft ht
  · rw [nonface_zero ft]
    exact W.zero_mem

theorem top_dimension {θ : Fin 5 → V → F} (h : Complex.HomologySphere 5 Δ)
    (interp : Interpolates Δ θ) (low : NoLowerSocle (linear Δ θ)) :
    finrank F (linear Δ θ ^ 5 : Submodule F (Ring Δ θ)) = 1 := by
  classical
  let _ := finite interp
  let _ := nontrivial Δ θ
  obtain ⟨x, hx⟩ := top_span h interp
  have nt : Nontrivial ↥(linear Δ θ ^ 5 : Submodule F (Ring Δ θ)) :=
    Submodule.nontrivial_iff_ne_bot.mpr (nonzero_power low le_rfl)
  have one : finrank F (Submodule.span F {x}) ≤ 1 := by
    simpa using finrank_span_le_card (R := F) ({x} : Set (Ring Δ θ))
  exact le_antisymm ((Submodule.finrank_mono hx).trans one) (finrank_pos (R := F))

#print axioms top_span
#print axioms top_dimension

end KiwiLean.P26a.FaceRing.Canonical
