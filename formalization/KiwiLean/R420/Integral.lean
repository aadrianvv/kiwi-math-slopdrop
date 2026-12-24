module

public import KiwiLean.P26a.QuadraticLifts

/-! # Integral representatives that survive reduction modulo two

Extend the polynomial lifting method of P26a to arbitrary homogeneous
degree by using products of a variable length list of vertices. -/
public section
noncomputable section
namespace KiwiLean.P26a.FaceRing.Lift
open MvPolynomial Canonical
set_option autoImplicit false

universe u
variable {V σ : Type u} {R K : Type*} [CommRing R] [Field K] [Fintype V]
    {d s : ℕ} (Δ : Complex V) (x : Fin d → V → R) (f : R →+* K)

@[expose] def word (R : Type*) [CommRing R] (a : Fin s → V) : MvPolynomial V R :=
  ∏ i, X (a i)

omit [Fintype V] in
theorem word_hom (R : Type*) [CommRing R] (a : Fin s → V) :
    (word R a).IsHomogeneous s := by
  induction s with
  | zero => simp [word,isHomogeneous_one]
  | succ s ih =>
    rw [word,Fin.prod_univ_succ,mul_comm]
    exact (ih (fun i => a i.succ)).mul (isHomogeneous_X R _)

theorem word_span (s : ℕ) :
    linear Δ (rows x f) ^ s ≤
      Submodule.span K (Set.range (images Δ x f (word (V:=V) (s:=s) R))) := by
  classical
  induction s with
  | zero =>
    rw [pow_zero (linear Δ (rows x f)),Submodule.one_le]
    apply Submodule.subset_span
    exact ⟨Fin.elim0,by simp [images,word]⟩
  | succ s ih =>
    rw [pow_succ' (linear Δ (rows x f)) s]
    apply (mul_le_mul_right ih (linear Δ (rows x f))).trans
    rw [linear,Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
    refine ⟨Fin.cons a b,?_⟩
    simp only [images,word,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,map_mul,map_X,vertex]

variable [DecidableEq V] {Δ} {z : Fin d → V → MvPolynomial σ ℤ}

theorem lift_homogeneous {y : Canonical.Ring Δ (rows z (high σ))}
    (hy : y ∈ linear Δ (rows z (high σ)) ^ s) (ne : y ≠ 0) :
    ∃ q : MvPolynomial V (MvPolynomial σ ℤ), q.IsHomogeneous s ∧
      Canonical.project Δ (rows z (low σ)) (MvPolynomial.map (low σ) q) ≠ 0 ∧
      ∃ t : Functions σ ℚ, Canonical.project Δ (rows z (high σ)) (MvPolynomial.map (high σ) q) =
        t • y := by
  classical
  let Q := word (s:=s) (V := V) (MvPolynomial σ ℤ)
  obtain ⟨ι,e,inj,span,lin⟩ := exists_linearIndependent' (Functions σ (ZMod 2)) (images Δ z (low σ) Q)
  let _ := Finite.of_injective _ inj
  let _ := Fintype.ofFinite ι
  let B := Q ∘ e
  have hom (j) : (B j).IsHomogeneous s :=
    word_hom _ _
  have full : linear Δ (rows z (low σ)) ^ s ≤
      Submodule.span (Functions σ (ZMod 2)) (Set.range (images Δ z (low σ) B)) :=
    (word_span Δ z (low σ) s).trans_eq span.symm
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


#print axioms lift_homogeneous
end KiwiLean.P26a.FaceRing.Lift
