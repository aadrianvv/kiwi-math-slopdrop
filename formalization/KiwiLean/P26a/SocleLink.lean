module

public import KiwiLean.P26a.FacetMonomial

public section

/-!
# Detecting the final degree of a link by the apex variable

Multiplication by the apex variable sends the ideal of a reduced star
into the ideal of the original reduction. In the top degree of the link
this operation is injective: a spanning facet monomial is sent to a
nonzero facet monomial of the sphere.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Stars

open MvPolynomial

variable {V F : Type*} [DecidableEq V] [Fintype V] [Field F] {Δ : Complex V}
    {d k : ℕ} {v : V} {p : MvPolynomial V F}

theorem apex_mul {θ : Fin d → V → F} (h : p ∈ reduced Δ {v} θ) :
    X v * p ∈ Δ.reduced θ := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h
  rw [mul_add]
  apply Submodule.mem_sup.mpr
  refine ⟨X v*x,?_,X v*y,Ideal.mul_mem_left _ _ hy,rfl⟩
  rw [← ideal_empty]
  intro m hm
  rw [Finset.empty_union] at hm
  rw [coeff_X_mul']
  split
  · rename_i hv
    apply hx
    apply Δ.down _ hm
    apply Finset.union_subset (Finset.singleton_subset_iff.mpr hv)
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    intro hz
    exact hi (by simp [hz])
  · rfl

variable (Δ v) [Fintype (Δ.Neighbors v)]

omit [Fintype V] in
theorem substitute_pure (x : V → F) (hp : p.IsHomogeneous k) :
    (substitute Δ v x p).IsHomogeneous k := by
  classical
  unfold substitute
  have aux (g : V → MvPolynomial (Δ.Neighbors v) F) (h : ∀ i, (g i).IsHomogeneous 1) :
      (aeval g p).IsHomogeneous k := by simpa only [one_mul] using hp.aeval g h
  apply aux
  intro i
  apply IsHomogeneous.add
  · split
    · exact form_hom _
    · exact isHomogeneous_zero _ _ _
  · split
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _

variable {Δ v} {θ : Fin (d+1) → V → F}

theorem membership_link (piv : Pivots Δ θ) :
    p ∈ reduced Δ {v} θ ↔
      substitute Δ v (θ (Fin.last d)) p ∈ (Δ.link v).reduced (remaining Δ v θ) := by
  have eq := elimination Δ v ∅ θ (piv.nonzero v) p
  simpa only [join, Finset.image_empty, show insert v (∅ : Finset V) = {v} by simp, reduced_empty] using eq

variable [HomologyField F]

theorem detect_link_top (h : Complex.HomologySphere (d+1) Δ) (piv : Pivots Δ θ)
    (hp : p.IsHomogeneous d) (zero : X v * p ∈ Δ.reduced θ) : p ∈ reduced Δ {v} θ := by
  let x := θ (Fin.last d)
  have link := h.of_vertex v
  obtain ⟨z,⟨⟨s,hs⟩,chain,_⟩,_⟩ := link.homology.top
  obtain ⟨face,card⟩ := chain s hs
  obtain ⟨c,hc⟩ := facet_spans link (piv.link v) face card (substitute_pure Δ v x hp)
  have mem : p - c • liftLink Δ v (mon F s) ∈ reduced Δ {v} θ := by
    rw [membership_link piv,map_sub,map_smul,substitute_lift]
    exact hc
  by_cases cz : c = 0
  · simpa only [cz,zero_smul,sub_zero] using mem
  have hz := apex_mul mem
  rw [mul_sub,mul_smul_comm,lift_mon] at hz
  have bad := ((Δ.reduced θ).sub_mem_iff_right zero).mp hz
  have vn : v ∉ s.image Subtype.val := by
    intro hv
    obtain ⟨w,_,e⟩ := Finset.mem_image.mp hv
    exact w.property.1 e.symm
  have full : Δ.face (insert v (s.image Subtype.val)) := face
  have size : (insert v (s.image Subtype.val)).card = d+1 := by
    rw [Finset.card_insert_of_notMem vn, Finset.card_image_of_injective _ Subtype.val_injective, card]
  exfalso
  apply facet_nonzero h piv (by omega) full size
  have rel := (Δ.reduced θ).smul_of_tower_mem c⁻¹ bad
  rw [inv_smul_smul₀ cz] at rel
  rw [mon,Finset.prod_insert vn]
  exact rel

#print axioms detect_link_top

end KiwiLean.P26a.FaceRing.Stars
