import KiwiLean.P26a.Squarefree
import KiwiLean.P26a.StarIdeal

/-! Any individual homogeneous raw relation at a fixed ray matrix has
an actual affine variation in the ray entries which remains a relation
for every ray matrix, even where quotient dimensions vary. This is the
finite-dimensional ingredient for continuous normalization of the top
degree functional. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical MvPolynomial
set_option autoImplicit false
variable {V : Type*} [Fintype V] {d k : ℕ}

private theorem degree_mul_form (b : V → ℝ) (p : MvPolynomial V ℝ) :
    homogeneousComponent k (p * form b) =
      if k = 0 then 0 else homogeneousComponent (k-1) p * form b := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul,map_add,hp,hq,map_add,add_mul]
    split <;> simp
  | monomial n c =>
    have hn := isHomogeneous_monomial (d:=n) c rfl
    rw [homogeneousComponent_of_mem (hn.mul (form_hom _)),homogeneousComponent_of_mem hn]
    split_ifs <;> first | rfl | omega

abbrev HomRep (V : Type*) (k : ℕ) := ↥(homogeneousSubmodule V ℝ k)

theorem relation_variation [DecidableEq V] (Δ : Complex V) (θ : Fin d → V → ℝ)
    (hk : k ≠ 0) (p : HomRep V k) (zero : Canonical.project Δ θ p.val = 0) :
    ∃ a : HomRep V k, ∃ b : Fin d → V → HomRep V k,
      p = a + ∑ i, ∑ v, θ i v • b i v ∧
      ∀ φ : Fin d → V → ℝ,
        Canonical.project Δ φ (a + ∑ i, ∑ v, φ i v • b i v : HomRep V k).val = 0 := by
  classical
  have mem : p.val ∈ Δ.reduced θ := Ideal.Quotient.eq_zero_iff_mem.mp zero
  obtain ⟨q,hq,r,hr,he⟩ := Submodule.mem_sup.mp mem
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial V ℝ)).mp hr
  let a : HomRep V k := ⟨homogeneousComponent k q,homogeneousComponent_mem _ _⟩
  let b (i : Fin d) (v : V) : HomRep V k :=
    ⟨homogeneousComponent (k-1) (c i) * X v,
      (mem_homogeneousSubmodule _ _).mpr (by
        have h := (homogeneousComponent_isHomogeneous (k-1) (c i)).mul (isHomogeneous_X ℝ v)
        rwa [show k-1+1=k by omega] at h)⟩
  have qmem : a.val ∈ Δ.ideal ℝ := by
    change homogeneousComponent k q ∈ Δ.ideal ℝ
    rw [← Stars.ideal_empty] at hq ⊢
    exact Stars.graded _ _ hq _
  have expression (φ : Fin d → V → ℝ) :
      (a + ∑ i, ∑ v, φ i v • b i v : HomRep V k).val =
        homogeneousComponent k q + ∑ i, homogeneousComponent (k-1) (c i) * form (φ i) := by
    simp only [Submodule.coe_add,Submodule.coe_sum,Submodule.coe_smul_of_tower,a,b]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [form,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [mul_smul_comm]
  refine ⟨a,b,?_ ,fun φ => ?_⟩
  · apply Subtype.ext
    rw [expression,← homogeneousComponent_eq_self ((mem_homogeneousSubmodule _ _).mp p.property),← he,
      map_add,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_mul,degree_mul_form,ite_eq_right hk]
  · rw [expression,map_add,map_sum]
    have z : Canonical.project Δ φ (homogeneousComponent k q) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_left qmem)
    rw [z,zero_add]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_mul]
    have r : Canonical.project Δ φ (form (φ i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_right
        (Ideal.subset_span (Set.mem_range_self i)))
    rw [r,mul_zero]

#print axioms relation_variation
end KiwiLean.R420.Wall
