module

public import KiwiLean.R420.Derivatives
public import KiwiLean.P26a.CanonicalTrace
public import KiwiLean.P26a.StarIdeal

public section

/-! # The polynomial equations for affine stresses

Specialize the differential pairing to a Stanley–Reisner ideal with
linear parameters. This gives the face support condition and the
ordinary directional derivative equations in the given coordinates.
-/
noncomputable section
namespace KiwiLean.R420
open MvPolynomial P26a.FaceRing P26a.Koszul
set_option autoImplicit false

variable {V K : Type*} [Field K] [Fintype V] {d : ℕ}

@[expose] def direction (x : V → K) (p : MvPolynomial V K) : MvPolynomial V K :=
  ∑ v, x v • pderiv v p

theorem pair_direction (x : V → K) (q p : MvPolynomial V K) :
    pair q (direction x p) = pair (q * form x) p := by
  simp only [direction,form,map_sum,map_smul,pair_pderiv,Finset.mul_sum,mul_smul_comm,
    LinearMap.sum_apply,LinearMap.smul_apply]

variable [CharZero K] (Δ : Complex V) (θ : Fin d → V → K)

theorem eq_zero_of_pair {p : MvPolynomial V K} (h : ∀ q, pair q p = 0) : p = 0 := by
  apply MvPolynomial.eq_zero_iff.mpr
  intro m
  have e := h (monomial m 1)
  rw [pair_monomial] at e
  exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr (weight_pos m).ne')

theorem face_support (p : MvPolynomial V K) :
    (∀ q ∈ Δ.ideal K, pair q p = 0) ↔ ∀ m ∈ p.support, Δ.face m.support := by
  classical
  rw [← Stars.ideal_empty]
  constructor
  · intro test m hm
    by_contra nf
    have mem : monomial m 1 ∈ Stars.ideal Δ K ∅ := by
      intro n hn
      rw [Finset.empty_union] at hn
      rw [coeff_monomial,ite_eq_right (show m ≠ n from fun h => nf (h.symm ▸ hn))]
    have e := test _ mem
    rw [pair_monomial] at e
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (weight_pos m).ne') (mem_support_iff.mp hm) e
  intro supp q hq
  rw [pair_symm,p.as_sum,map_sum,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro m hm
  have scale : monomial m (p.coeff m) = p.coeff m • monomial m 1 := by
    rw [smul_monomial,smul_eq_mul,mul_one]
  rw [scale,map_smul,LinearMap.smul_apply,pair_monomial,
    hq m (by rw [Finset.empty_union]; exact supp m hm),mul_zero,smul_zero]

theorem stress_iff (p : MvPolynomial V K) (s : ℕ) :
    p ∈ stresses (Δ.reduced θ) s ↔ p.IsHomogeneous s ∧
      (∀ m ∈ p.support, Δ.face m.support) ∧ ∀ i, direction (θ i) p = 0 := by
  rw [← face_support]
  constructor
  · intro hp
    refine ⟨hp.1,fun q hq => hp.2 q (Submodule.mem_sup_left hq),fun i => ?_⟩
    apply eq_zero_of_pair
    intro q
    rw [pair_direction]
    exact hp.2 _ (Submodule.mem_sup_right
      ((Ideal.span _).mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i))))
  rintro ⟨hp,face,dir⟩
  refine ⟨hp,fun q hq => ?_⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hq
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial V K)).mp hb
  rw [map_add,LinearMap.add_apply,face _ ha,zero_add,map_sum,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [smul_eq_mul,← pair_direction,dir,map_zero]

@[expose] def augmented (p : V → Fin d → K) : Fin (d+1) → V → K :=
  prepend 1 (fun i v => p v i)

@[expose] def affine (p : V → Fin d → K) (s : ℕ) : Submodule K (MvPolynomial V K) :=
  stresses (Δ.reduced (augmented p)) s

theorem affine_iff (p : V → Fin d → K) (s : ℕ) (f : MvPolynomial V K) :
    f ∈ affine Δ p s ↔ f.IsHomogeneous s ∧ (∀ m ∈ f.support, Δ.face m.support) ∧
      (∑ v, pderiv v f) = 0 ∧ ∀ i, (∑ v, p v i • pderiv v f) = 0 := by
  rw [affine,stress_iff]
  simp only [Fin.forall_fin_succ,augmented,prepend_zero,prepend_succ,direction,Pi.one_apply,
    one_smul]

theorem affine_recovery_iff (p : V → Fin d → K) (m : ℕ) :
    affine Δ p 1 = Submodule.span K {r | ∃ f ∈ affine Δ p (m+1),
      ∃ l : List V, l.length = m ∧ partials l f = r} ↔
      Detects (Δ.reduced (augmented p)) m :=
  eq_comm.trans (derivative_span_iff _ (Canonical.graded _ _) m)

#print axioms affine_iff
#print axioms affine_recovery_iff
end KiwiLean.R420
