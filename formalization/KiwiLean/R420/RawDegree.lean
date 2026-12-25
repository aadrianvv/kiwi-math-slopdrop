module

public import KiwiLean.R420.RawRing
public import KiwiLean.R420.Detection

/-! # The angular ideal in degree two -/
public section
noncomputable section
namespace KiwiLean.R420.Origin
open P26a.FaceRing P26a.FaceRing.Canonical MvPolynomial
set_option autoImplicit false

variable {V : Type*} [Fintype V] {d : ℕ} (Δ : Complex V) (θ : Fin d → V → ℝ)
local notation "π" => Canonical.project Δ θ

private theorem component_two (a : V → ℝ) (x : MvPolynomial V ℝ) :
    homogeneousComponent 2 (x * form a) = form a * homogeneousComponent 1 x := by
  induction x using MvPolynomial.induction_on' with
  | add x y hx hy => rw [add_mul,map_add,hx,hy,map_add,mul_add]
  | monomial n c =>
    have hn := isHomogeneous_monomial (d:=n) c rfl
    rw [homogeneousComponent_of_mem (hn.mul (form_hom a)),homogeneousComponent_of_mem hn]
    simp only [show (2:ℕ) = 1+1 from rfl,Nat.add_right_cancel_iff]
    split <;> simp [mul_comm]

theorem raw_degree (x : MvPolynomial V ℝ) (hx : x.IsHomogeneous 2) :
    π x = 0 ↔ ∃ s : Fin d → V → ℝ, raw Δ x = ∑ i, product Δ (θ i) (s i) := by
  classical
  constructor
  · intro h
    have mem : x ∈ Δ.reduced θ := Ideal.Quotient.eq_zero_iff_mem.mp h
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp mem
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial V ℝ)).mp hb
    choose s hs using fun i => form_exists (homogeneousComponent_isHomogeneous 1 (c i))
    have z : raw Δ (homogeneousComponent 2 a) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [← Stars.ideal_empty] at ha ⊢
      exact Stars.graded _ a ha _
    refine ⟨s,?_⟩
    rw [← homogeneousComponent_eq_self hx,← e,map_add,map_add,z,zero_add,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_mul,component_two,← hs i]
    rfl
  rintro ⟨s,e⟩
  let f := Ideal.Quotient.liftₐ (Δ.ideal ℝ) (Canonical.project Δ θ) (by
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_left ha))
  change f (raw Δ x) = 0
  rw [e,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  change π (form (θ i) * form (s i)) = 0
  have z : π (form (θ i)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_right
      (Ideal.subset_span (Set.mem_range_self i)))
  rw [map_mul,z,zero_mul]

@[expose] def descend : (V → ℝ) →ₗ[ℝ] Canonical.Ring Δ θ :=
  (Canonical.project Δ θ).toLinearMap.comp forms

theorem descend_ker :
    LinearMap.ker (descend Δ θ) = Submodule.span ℝ (Set.range θ) := by
  ext a
  change π (form a) = 0 ↔ _
  exact Ideal.Quotient.eq_zero_iff_mem.trans (form_mem_iff _)

theorem degree_two (x y z : V → ℝ) :
    descend Δ θ x * descend Δ θ y = descend Δ θ 1 * descend Δ θ z ↔
      ∃ s : Fin d → V → ℝ, product Δ x y = product Δ 1 z + ∑ i, product Δ (θ i) (s i) := by
  change π (form x) * π (form y) = π (form 1) * π (form z) ↔ _
  rw [← map_mul,← map_mul,← sub_eq_zero,← map_sub,raw_degree Δ θ _
    (((form_hom x).mul (form_hom y)).sub ((form_hom 1).mul (form_hom z))),map_sub]
  exact exists_congr fun _ => sub_eq_iff_eq_add'

#print axioms degree_two
end KiwiLean.R420.Origin
