module

public import KiwiLean.P26a.LiftRelations
public import KiwiLean.P26a.TopDegree

public section

/-!
# Lifting generators in the reduced ring

Lift the spanning property and then discard the ideal columns, using
homogeneity of the face and parameter ideals. In the top degree, a
single nonzero polynomial spans, and the lift therefore cannot vanish.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Lift

noncomputable section

open MvPolynomial Canonical Module

universe u

variable {V L : Type u} {R K J : Type*} [CommRing R] [Field K] [Field L]
    [Fintype V] [DecidableEq V] {Δ : Complex V} {d : ℕ} {x : Fin d → V → R}
    {f : R →+* K} {g : R →+* L}

theorem spanning (inj : Function.Injective g) {k : ℕ} (B : J → MvPolynomial V R)
    (hom : ∀ j, (B j).IsHomogeneous k)
    (full : linear Δ (rows x f) ^ k ≤ Submodule.span K (Set.range (images Δ x f B))) :
    linear Δ (rows x g) ^ k ≤ Submodule.span L (Set.range (images Δ x g B)) := by
  let ψ := Canonical.project Δ (rows x g)
  have high := lift_span f g inj k (columns Δ x f g B) (degree_span Δ x f g B full)
  rw [← component]
  apply (Submodule.map_mono high).trans
  rw [Submodule.map_span,← Set.range_comp,Submodule.map_span,← Set.range_comp]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change ψ (homogeneousComponent k (MvPolynomial.map g (columns Δ x f g B j))) ∈ _
  cases j with
  | inl j =>
    change ψ (homogeneousComponent k (MvPolynomial.map g (B j))) ∈ _
    rw [homogeneousComponent_eq_self ((hom j).map g)]
    exact Submodule.subset_span (Set.mem_range_self j)
  | inr r =>
    have zero : ψ (homogeneousComponent k (MvPolynomial.map g r.val)) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      obtain ⟨p,_,mem⟩ := r
      change homogeneousComponent k (MvPolynomial.map g p) ∈ Δ.reduced (rows x g)
      rw [← Stars.reduced_empty] at mem ⊢
      exact Stars.graded_reduced mem k
    change ψ (homogeneousComponent k (MvPolynomial.map g r.val)) ∈ _
    rw [zero]
    exact Submodule.zero_mem _

theorem top_generated (h : Complex.HomologySphere d Δ)
    (interp : Interpolates Δ (rows x f)) {q : MvPolynomial V R}
    (hom : q.IsHomogeneous d) (ne : Canonical.project Δ (rows x f) (MvPolynomial.map f q) ≠ 0) :
    linear Δ (rows x f) ^ d ≤
      Submodule.span K (Set.range (images Δ x f (fun _ : Unit => q))) := by
  let y := Canonical.project Δ (rows x f) (MvPolynomial.map f q)
  let W := Submodule.span K (Set.range (images Δ x f (fun _ : Unit => q)))
  obtain ⟨z,le⟩ := top_span h interp
  have mem : y ∈ linear Δ (rows x f) ^ d := by
    rw [← component]
    exact ⟨_,(mem_homogeneousSubmodule _ _).mpr (hom.map f),rfl⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (le mem)
  have nz : c ≠ 0 := by
    intro eq
    rw [eq,zero_smul] at hc
    exact ne hc.symm
  apply le.trans
  rw [Submodule.span_singleton_le_iff_mem]
  have sub : y ∈ W := Submodule.subset_span ⟨(),rfl⟩
  rw [← hc] at sub
  simpa only [inv_smul_smul₀ nz] using W.smul_mem c⁻¹ sub

theorem top_nonzero {x : Fin 5 → V → R} (h : Complex.HomologySphere 5 Δ)
    (interp : Interpolates Δ (rows x f)) (high : Standard Δ (rows x g))
    (inj : Function.Injective g) {q : MvPolynomial V R}
    (hom : q.IsHomogeneous 5) (ne : Canonical.project Δ (rows x f) (MvPolynomial.map f q) ≠ 0) :
    Canonical.project Δ (rows x g) (MvPolynomial.map g q) ≠ 0 := by
  intro zero
  have le := spanning inj (fun _ : Unit => q) (fun _ => hom) (top_generated h interp hom ne)
  have bot : linear Δ (rows x g) ^ 5 = ⊥ := by
    apply bot_unique
    apply le.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨_,rfl⟩
    exact zero
  have dim := high.top
  rw [bot,finrank_bot] at dim
  contradiction

#print axioms spanning
#print axioms top_nonzero

end

end KiwiLean.P26a.FaceRing.Lift
