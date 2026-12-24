module

public import KiwiLean.P26a.LiftSpanning
public import KiwiLean.P26a.PrimitiveCoefficients

public section

/-!
# Lifting a quadratic with nonzero reduction

Select a monomial basis in degree two over the mod-two function field.
The same list spans the corresponding space over the rational function
field by rank comparison. A primitive integral combination representing
a nonzero quadratic up to scale stays nonzero modulo two, by the
original linear independence.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Lift

noncomputable section

open MvPolynomial Canonical

universe u

variable {V σ : Type u} {R K J : Type*} [CommRing R] [Field K] [Fintype V]
    (Δ : Complex V) (x : Fin 5 → V → R) (f : R →+* K)

@[expose] def quadratic (R : Type*) [CommRing R] (p : V × V) : MvPolynomial V R :=
  X p.1 * X p.2

theorem quadratic_span :
    linear Δ (rows x f) ^ 2 ≤ Submodule.span K (Set.range (images Δ x f (quadratic R))) := by
  rw [linear,sq,Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
  refine ⟨(a,b),?_⟩
  rw [images,quadratic,map_mul,map_X,map_X,map_mul]
  rfl

theorem image_sum {d : ℕ} (x : Fin d → V → R) [Fintype J] (B : J → MvPolynomial V R) (c : J → R) :
    Canonical.project Δ (rows x f) (MvPolynomial.map f (∑ j, C (c j) * B j)) =
      ∑ j, f (c j) • images Δ x f B j := by
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_C,C_mul',map_smul]
  rfl

abbrev low (σ : Type*) := specialize σ (ZMod 2)
abbrev high (σ : Type*) := specialize σ ℚ

variable [DecidableEq V] {Δ} {z : Fin 5 → V → MvPolynomial σ ℤ}

theorem lift_quadratic {y : Canonical.Ring Δ (rows z (high σ))}
    (hy : y ∈ linear Δ (rows z (high σ)) ^ 2) (ne : y ≠ 0) :
    ∃ q : MvPolynomial V (MvPolynomial σ ℤ), q.IsHomogeneous 2 ∧
      Canonical.project Δ (rows z (low σ)) (MvPolynomial.map (low σ) q) ≠ 0 ∧
      ∃ t : Functions σ ℚ, Canonical.project Δ (rows z (high σ)) (MvPolynomial.map (high σ) q) =
        t • y := by
  classical
  let Q := quadratic (V := V) (MvPolynomial σ ℤ)
  obtain ⟨ι,e,inj,span,lin⟩ := exists_linearIndependent' (Functions σ (ZMod 2)) (images Δ z (low σ) Q)
  let _ := Finite.of_injective _ inj
  let _ := Fintype.ofFinite ι
  let B := Q ∘ e
  have hom (j) : (B j).IsHomogeneous 2 :=
    (isHomogeneous_X _ (e j).1).mul (isHomogeneous_X _ (e j).2)
  have full : linear Δ (rows z (low σ)) ^ 2 ≤
      Submodule.span (Functions σ (ZMod 2)) (Set.range (images Δ z (low σ) B)) :=
    (quadratic_span Δ z (low σ)).trans_eq span.symm
  have mem := spanning (injective σ) B hom full hy
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Functions σ ℚ)).mp mem
  have cn : c ≠ 0 := by
    rintro rfl
    simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero] at hc
    exact ne hc.symm
  obtain ⟨d,⟨j,nz⟩,t,scale⟩ := primitive c cn
  refine ⟨∑ i, C (d i) * B i,IsHomogeneous.sum _ _ _ (fun i _ => (hom i).C_mul _),?_,t,?_⟩
  · rw [image_sum]
    intro zero
    exact nz (Fintype.linearIndependent_iff.mp lin (fun i => low σ (d i)) zero j)
  · rw [image_sum,← hc,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change specialize σ ℚ (d i) • _ = _
    rw [scale,mul_smul]

#print axioms lift_quadratic

end

end KiwiLean.P26a.FaceRing.Lift
