module

public import KiwiLean.P26a.Regularity

public section

/-!
# Descending the top cohomology class

Each parameter lowers cochain degree by one and raises polynomial
degree by one. Exactness for polynomial degree greater than the number
of parameters already used supplies the next representative. Regularity
ensures that this operation preserves nontriviality. At the end we
obtain a nonzero element in the top degree of the Artinian reduction.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Stars

open MvPolynomial Chains Module Matrix

variable {V F : Type*} [DecidableEq V] [Fintype V] [Field F] [HomologyField F]
    {Δ : Complex V} {d k n : ℕ} {o : V → ℕ}

@[expose] def NonBoundary (o : V → ℕ) (θ : Fin n → V → F) (c : Cochain Δ F (k+1)) : Prop :=
  ∀ y : Cochain Δ F k, ¬ Null θ (c - delta o Δ _ k y)

private theorem initial (inj : Function.Injective o) (h : Δ.SphereHomology (k+1))
    (θ : Fin 0 → V → F) :
    ∃ c : Cochain Δ F (k+1), Pure 0 c ∧ Null θ (delta o Δ _ (k+1) c) ∧ NonBoundary o θ c := by
  have rank := top_rank o F inj h
  have ex : ∃ x : Face Δ (k+1) → F, x ∉ (delta o Δ F k).range := by
    by_contra! h
    have surj : Function.Surjective (matrix o F Δ k)ᵀ.mulVec := h
    have eq := Matrix.mulVec_surjective_iff_rank_eq_card.mp surj
    rw [Matrix.rank_transpose] at eq
    exact rank.ne eq
  obtain ⟨x,hx⟩ := ex
  refine ⟨fun s => C (x s), fun _ => isHomogeneous_C _ _, ?_, ?_⟩
  · intro t
    have bad := h.dim _ t.face
    rw [t.card] at bad
    omega
  · intro y b
    apply hx
    refine ⟨fun s => (y s).coeff 0, ?_⟩
    funext t
    have mem := b t
    rw [reduced_zero] at mem
    have eq := mem 0 (by simpa using t.face)
    change (C (x t) : MvPolynomial V F).coeff 0 -
      (delta o Δ (MvPolynomial V F) k y t).coeff 0 = 0 at eq
    rw [coeff_zero_C, coefficient, sub_eq_zero] at eq
    exact eq.symm

private theorem descend {θ : Fin (n+1) → V → F} (inj : Function.Injective o)
    (h : Δ.SphereHomology d) (reg : LocalRegular Δ θ) (c : Cochain Δ F (k+1))
    (pure : Pure n c) (zero : Null (tail θ) (delta o Δ _ (k+1) c))
    (nb : NonBoundary o (tail θ) c) :
    ∃ b : Cochain Δ F k, Pure (n+1) b ∧ Null θ (delta o Δ _ k b) ∧
      ∀ z : Cochain Δ F k, delta o Δ _ k z = 0 → ¬ Null θ (b - z) := by
  let a := form (θ 0)
  have clos : Null (tail θ) (delta o Δ _ (k+1) (a • c)) := by
    rw [map_smul]
    exact zero.smul _
  obtain ⟨b,hb,eq⟩ := reduced_exact inj h reg.prev (by unfold Range; omega)
    (a • c) (pure.multiply _) clos
  refine ⟨b,hb,?_,?_⟩
  · have mult : Null θ (a • c) := fun _ => multiple _
    have good := mult.sub eq.lift
    rwa [sub_sub_cancel] at good
  · intro z hz bad
    choose y hy using fun s => remove (bad s)
    have rep : Null (tail θ) ((b-z) - a • y) := hy
    have diff := rep.diff o
    rw [map_sub,map_sub,hz,sub_zero,map_smul] at diff
    have test := eq.add diff
    rw [sub_add_sub_cancel,← smul_sub] at test
    exact nb y (reg.cancel test)

theorem top_class {θ : Fin n → V → F} (inj : Function.Injective o)
    (h : Δ.SphereHomology (k+1+n)) (reg : LocalRegular Δ θ) :
    ∃ c : Cochain Δ F (k+1), Pure n c ∧ Null θ (delta o Δ _ (k+1) c) ∧ NonBoundary o θ c := by
  induction n generalizing k with
  | zero => exact initial inj h θ
  | succ n ih =>
    rw [show k+1+(n+1) = k+1+1+n by omega] at h
    obtain ⟨c,hc,z,nz⟩ := ih h reg.prev
    obtain ⟨b,hb,zb,nb⟩ := descend inj h reg c hc z nz
    exact ⟨b,hb,zb,fun y => nb _ (delta_square o inj y)⟩

theorem top_polynomial {θ : Fin (n+1) → V → F} (inj : Function.Injective o)
    (h : Δ.SphereHomology (n+1)) (reg : LocalRegular Δ θ) :
    ∃ p : MvPolynomial V F, p.IsHomogeneous (n+1) ∧ p ∉ Δ.reduced θ := by
  have h' : Δ.SphereHomology (0+1+n) := by rw [show 0+1+n=n+1 by omega]; exact h
  obtain ⟨c,hc,z,nz⟩ := top_class inj h' reg.prev
  obtain ⟨b,hb,_,nb⟩ := descend inj h reg c hc z nz
  let e := (⟨∅,Δ.empty,rfl⟩ : Face Δ 0)
  refine ⟨b e,hb e,?_⟩
  intro mem
  apply nb 0 (map_zero _)
  rw [sub_zero]
  intro s
  rw [show s = e from Face.ext (empty_face s)]
  exact (reduced_empty θ).symm ▸ mem

#print axioms top_class
#print axioms top_polynomial

end KiwiLean.P26a.FaceRing.Stars
