module

public import KiwiLean.P26a.TopClass

public section

/-!
# Every facet monomial generates the top degree

The class obtained by descending the top cocycle is nonzero. By
propagation across ridges every single facet monomial spans the top
degree, so no facet monomial vanishes.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Stars

open MvPolynomial Canonical Module

variable {V F : Type*} [DecidableEq V] [Fintype V] [Field F] {Δ : Complex V}
    {d : ℕ} {s : Finset V} {θ : Fin d → V → F}

theorem facet_spans (h : Complex.HomologySphere d Δ) (piv : Pivots Δ θ)
    (face : Δ.face s) (card : s.card = d) {p : MvPolynomial V F} (hom : p.IsHomogeneous d) :
    ∃ c : F, p - c • mon F s ∈ Δ.reduced θ := by
  let W := Submodule.span F {square Δ θ s}
  have start : square Δ θ s ∈ W := Submodule.subset_span (Set.mem_singleton _)
  have incl : faces Δ θ d ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, ht, rfl⟩
    by_cases ft : Δ.face t
    · exact h.propagate (closed piv.interpolate W) face card start t ft ht
    · rw [nonface_zero ft]
      exact W.zero_mem
  have mem : Canonical.project Δ θ p ∈ W := by
    apply incl
    apply power_le_faces piv.interpolate
    rw [← component]
    exact ⟨p,(mem_homogeneousSubmodule _ _).mpr hom,rfl⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  refine ⟨c,?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Canonical.project Δ θ (p - c • mon F s) = 0
  rw [map_sub,map_smul,mon,map_prod,sub_eq_zero]
  exact hc.symm

variable [HomologyField F]

theorem facet_nonzero (h : Complex.HomologySphere d Δ) (piv : Pivots Δ θ)
    (hd : 0 < d) (face : Δ.face s) (card : s.card = d) : mon F s ∉ Δ.reduced θ := by
  cases d with
  | zero => omega
  | succ k =>
    intro hz
    obtain ⟨o,inj⟩ := Countable.exists_injective_nat V
    obtain ⟨p,hp,ne⟩ := top_polynomial inj h.homology (local_regularity h piv)
    obtain ⟨c,hc⟩ := facet_spans h piv face card hp
    exact ne (((Δ.reduced θ).sub_mem_iff_left ((Δ.reduced θ).smul_of_tower_mem c hz)).mp hc)

#print axioms facet_spans
#print axioms facet_nonzero

end KiwiLean.P26a.FaceRing.Stars
