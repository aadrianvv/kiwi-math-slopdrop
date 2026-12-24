module

public import KiwiLean.P26a.CoefficientRank

public section

/-!
# Lifting relations of a parameter reduction

Use all common relations over a coefficient ring as extra columns.
Each generator of the face ideal and each parameter form admits such
a lift. Multiplying by monomials suffices to span the entire ideal
as a vector space, even for a non-surjective coefficient map.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Lift

noncomputable section

open MvPolynomial Canonical

variable {V R K L J : Type*} [CommRing R] [Field K] [Field L]
    [Fintype V] {d : ℕ} (Δ : Complex V) (x : Fin d → V → R) (f : R →+* K) (g : R →+* L)

@[expose] def rows : Fin d → V → K := fun i v => f (x i v)

abbrev Common := {p : MvPolynomial V R //
  MvPolynomial.map f p ∈ Δ.reduced (rows x f) ∧ MvPolynomial.map g p ∈ Δ.reduced (rows x g)}

private theorem lift_multiple {S : Submodule K (MvPolynomial V K)}
    (cover : ∀ p : Common Δ x f g, MvPolynomial.map f p.val ∈ S)
    (p : Common Δ x f g) (q : MvPolynomial V K) :
    q * MvPolynomial.map f p.val ∈ S := by
  induction q using MvPolynomial.induction_on' with
  | add a b ha hb => rw [add_mul]; exact S.add_mem ha hb
  | monomial m c =>
    let r : Common Δ x f g := ⟨monomial m 1 * p.val, by
      rw [map_mul,map_mul]
      exact ⟨Ideal.mul_mem_left _ _ p.property.1, Ideal.mul_mem_left _ _ p.property.2⟩⟩
    have mem := S.smul_mem c (cover r)
    dsimp only [r] at mem
    rwa [map_mul,map_monomial,map_one,← smul_mul_assoc,smul_monomial,smul_eq_mul,mul_one] at mem

private theorem lift_form (i : Fin d) : MvPolynomial.map f (∑ v, C (x i v) * X v) =
    form (rows x f i) := by
  simp only [map_sum,map_mul,map_C,map_X,← C_mul',form,rows]

private theorem lift_nonface {s : Finset V} (bad : ¬ Δ.face s) :
    MvPolynomial.map f (∏ v ∈ s, X v) ∈ Δ.reduced (rows x f) := by
  simp only [map_prod,map_X]
  exact Submodule.mem_sup_left (Ideal.subset_span ⟨s,bad,rfl⟩)

theorem lift_reduced {S : Submodule K (MvPolynomial V K)}
    (cover : ∀ p : Common Δ x f g, MvPolynomial.map f p.val ∈ S)
    {p : MvPolynomial V K} (hp : p ∈ Δ.reduced (rows x f)) : p ∈ S := by
  let I : Ideal (MvPolynomial V K) := {
    carrier := {a | ∀ q, q*a ∈ S}
    zero_mem' := fun q => by rw [mul_zero]; exact S.zero_mem
    add_mem' := fun ha hb q => by rw [mul_add]; exact S.add_mem (ha q) (hb q)
    smul_mem' := fun a _ ha q => by rw [smul_eq_mul,← mul_assoc]; exact ha _ }
  have le : Δ.reduced (rows x f) ≤ I := by
    apply sup_le
    · apply Complex.ideal_le
      intro s hs
      let r : Common Δ x f g := ⟨∏ v ∈ s, X v, lift_nonface Δ x f hs.1,
        lift_nonface Δ x g hs.1⟩
      intro q
      simpa only [r,map_prod,map_X,mon] using lift_multiple Δ x f g cover r q
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      let r : Common Δ x f g := ⟨∑ v, C (x i v) * X v, by
        rw [lift_form,lift_form]
        exact ⟨Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self i)),
          Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self i))⟩⟩
      intro q
      simpa only [r,lift_form] using lift_multiple Δ x f g cover r q
  simpa only [one_mul] using le hp 1

@[expose] def columns (B : J → MvPolynomial V R) :
    J ⊕ Common Δ x f g → MvPolynomial V R := Sum.elim B Subtype.val

@[expose] def images (B : J → MvPolynomial V R) (j : J) : Canonical.Ring Δ (rows x f) :=
  Canonical.project Δ (rows x f) (MvPolynomial.map f (B j))

theorem degree_span {k : ℕ} (B : J → MvPolynomial V R)
    (full : linear Δ (rows x f) ^ k ≤ Submodule.span K (Set.range (images Δ x f B))) :
    homogeneousSubmodule V K k ≤
      Submodule.span K (Set.range fun j => MvPolynomial.map f (columns Δ x f g B j)) := by
  let S := Submodule.span K (Set.range fun j => MvPolynomial.map f (columns Δ x f g B j))
  let ψ := Canonical.project Δ (rows x f)
  intro p hp
  have le : Submodule.span K (Set.range (images Δ x f B)) ≤ S.map ψ.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨_, Submodule.subset_span (Set.mem_range_self (.inl j)),rfl⟩
  rw [← component] at full
  obtain ⟨q,hq,eq⟩ := le (full (show ψ p ∈ _ from ⟨p,hp,rfl⟩))
  have mem : q - p ∈ Δ.reduced (rows x f) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change ψ (q-p) = 0
    rw [map_sub,sub_eq_zero]
    exact eq
  have sub : q - p ∈ S := lift_reduced Δ x f g (S := S)
    (fun r => Submodule.subset_span ⟨Sum.inr r,rfl⟩) mem
  exact (S.sub_mem_iff_right hq).mp sub

#print axioms degree_span

end

end KiwiLean.P26a.FaceRing.Lift
