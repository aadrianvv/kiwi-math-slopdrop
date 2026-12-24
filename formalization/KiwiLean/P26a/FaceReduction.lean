module

public import KiwiLean.P26a.FaceIdeal

public section

/-!
# Degree one and two in the face ring

The kernel in degree one of the quotient map is exactly the span of the
parameters. In degree two we reassemble a product from the polarized
square and edge entries. Consequently ordinary regularity of the parameters
implies the regularity of the graph product used for linear syzygies.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing

noncomputable section

open MvPolynomial Koszul RigidityMatrix GradedPencil

variable {V L R : Type*} [Field L] {d : ℕ}

private def linearPart (p : MvPolynomial V L) (i : V) : L := constantCoeff (pderiv i p)

private def linearIdeal (W : Submodule L (V → L)) : Ideal (MvPolynomial V L) where
  carrier := {p | constantCoeff p = 0 ∧ linearPart p ∈ W}
  zero_mem' := ⟨map_zero _, by
    have he : linearPart (0 : MvPolynomial V L) = 0 := by funext i; simp [linearPart]
    rw [he]; exact W.zero_mem⟩
  add_mem' {p q} hp hq := by
    refine ⟨by rw [map_add, hp.1, hq.1, zero_add], ?_⟩
    have eq : linearPart (p + q) = linearPart p + linearPart q := by
      funext i; simp [linearPart]
    rw [eq]
    exact W.add_mem hp.2 hq.2
  smul_mem' a p hp := by
    refine ⟨by rw [smul_eq_mul, map_mul, hp.1, mul_zero], ?_⟩
    have eq : linearPart (a • p) = constantCoeff a • linearPart p := by
      funext i
      rw [smul_eq_mul, linearPart, pderiv_mul, map_add, map_mul, map_mul, hp.1, mul_zero,
        zero_add]
      rfl
    rw [eq]
    exact W.smul_mem _ hp.2

variable {Δ : Complex V}

private theorem ideal_le_linear (W : Submodule L (V → L)) : Δ.ideal L ≤ linearIdeal W := by
  classical
  apply Complex.ideal_le
  intro s hs
  have large : 1 < s.card := by
    by_contra! h
    rcases Nat.eq_zero_or_pos s.card with eq | pos
    · exact hs.1 ((Finset.card_eq_zero.mp eq).symm ▸ Δ.empty)
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
      exact hs.1 (Δ.vertex i)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨j, hj, hne⟩ := Finset.exists_mem_ne large i
  have div : X i * X j ∣ mon L s := by
    rw [← Finset.prod_pair (f := fun k => (X k : MvPolynomial V L)) (Ne.symm hne)]
    exact Finset.prod_dvd_prod_of_subset {i,j} s X (Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩)
  apply (linearIdeal W).mem_of_dvd div
  refine ⟨by rw [map_mul, constantCoeff_X, zero_mul], ?_⟩
  have zero : linearPart (X i * X j : MvPolynomial V L) = 0 := by
    funext k
    simp [linearPart]
  rw [zero]
  exact W.zero_mem

variable [Fintype V] {θ : Fin d → V → L}

private theorem form_linear (x : V → L) : linearPart (form x) = x := by
  classical
  funext i
  rw [linearPart, form, map_sum, map_sum, Finset.sum_eq_single i]
  · rw [Derivation.map_smul, pderiv_X_self, constantCoeff_smul, map_one, smul_eq_mul, mul_one]
  · intro j _ h
    rw [Derivation.map_smul, pderiv_X_of_ne h, smul_zero, map_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem form_mem_iff (x : V → L) :
    form x ∈ Δ.reduced θ ↔ x ∈ Submodule.span L (Set.range θ) := by
  let W := Submodule.span L (Set.range θ)
  have incl : Δ.reduced θ ≤ linearIdeal W := by
    apply sup_le (ideal_le_linear W)
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨by simp [form, constantCoeff_smul], ?_⟩
    rw [form_linear]
    exact Submodule.subset_span (Set.mem_range_self i)
  constructor
  · intro h
    have mem : linearPart (form x) ∈ W := (incl h).2
    rwa [form_linear] at mem
  · intro hx
    induction hx using Submodule.span_induction with
    | mem a h =>
      obtain ⟨i, rfl⟩ := h
      exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self i))
    | zero => simp [form]
    | add a b _ _ ha hb =>
      have he : form (a + b) = form a + form b := by
        simp only [form, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [he]
      exact (Δ.reduced θ).add_mem ha hb
    | smul c a _ ha =>
      have he : form (c • a) = C c * form a := by
        simp only [C_mul', form, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
      rw [he]
      exact (Δ.reduced θ).mul_mem_left _ ha

variable [CommRing R] [Algebra L R] {P : Pieces L R} (Q : QuotientData Δ θ P)

theorem QuotientData.ker_project : LinearMap.ker (project Q.a) = Submodule.span L (Set.range θ) := by
  ext x
  rw [LinearMap.mem_ker, ← form_mem_iff (Δ := Δ), ← Q.ker, RingHom.mem_ker, vertexEval_form]
  exact ⟨fun h => by rw [h, Submodule.coe_zero], fun h => Subtype.ext h⟩

variable [DecidableEq V] [CharZero L]

@[expose] def entry (Δ : Complex V) (φ : MvPolynomial V L →ₐ[L] R) (i j : V) :
    (Slots Δ.Edge → L) →ₗ[L] R := by
  classical
  exact if h : i = j ∨ Δ.Edge i j then
    (LinearMap.proj (R := L) (φ := fun _ : Slots Δ.Edge => L) ⟨(i, j), h⟩).smulRight
      (φ (X i) * φ (X j))
  else 0

@[expose] def decode (Δ : Complex V) (φ : MvPolynomial V L →ₐ[L] R) :
    (Slots Δ.Edge → L) →ₗ[L] R :=
  (2 : L)⁻¹ • ∑ i, ∑ j, entry Δ φ i j

omit [Fintype V] [CharZero L] in
private theorem entry_product (φ : MvPolynomial V L →ₐ[L] R) (kill : Δ.ideal L ≤ RingHom.ker φ)
    (x y : V → L) (i j : V) : entry Δ φ i j (product L Δ.Edge x y) =
      (x i * y j + x j * y i) • (φ (X i) * φ (X j)) := by
  classical
  unfold entry
  split
  · rfl
  · rename_i h
    have ne : i ≠ j := fun e => h (.inl e)
    have bad : ¬ Δ.face {i,j} := fun face => h (.inr ⟨ne, face⟩)
    have zero := RingHom.mem_ker.mp (kill (Ideal.subset_span ⟨{i,j}, bad, rfl⟩))
    rw [mon, Finset.prod_pair ne, map_mul] at zero
    rw [zero, smul_zero, LinearMap.zero_apply]

theorem decode_product (φ : MvPolynomial V L →ₐ[L] R) (kill : Δ.ideal L ≤ RingHom.ker φ)
    (x y : V → L) :
    decode Δ φ (product L Δ.Edge x y) = φ (form x) * φ (form y) := by
  let f := fun i j => (x i * y j) • (φ (X i) * φ (X j))
  have eq (i j) : entry Δ φ i j (product L Δ.Edge x y) = f i j + f j i := by
    rw [entry_product φ kill, add_smul, mul_comm (φ (X i)) (φ (X j))]
    simp only [f, mul_comm (φ (X j)) (φ (X i))]
  have sum : ∑ i, ∑ j, f i j = φ (form x) * φ (form y) := by
    rw [form, form, map_sum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, f, mul_comm (x i)]
  simp only [decode, LinearMap.smul_apply, LinearMap.sum_apply, eq, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i), sum, ← two_smul L, inv_smul_smul₀ two_ne_zero]

/-- The linear maps for the syzygy argument, constructed from the face
ring presentation. -/
@[expose] noncomputable def QuotientData.reduction : Reduction P (product L Δ.Edge) θ where
  q := project Q.a
  ρ := decode Δ (vertexEval Q.a)
  ker := Q.ker_project
  product x y := by
    have kill : Δ.ideal L ≤ RingHom.ker (vertexEval Q.a) := by rw [Q.ker]; exact le_sup_left
    rw [decode_product _ kill, vertexEval_form, vertexEval_form]

/-- The linear parameters are non-zero-divisors successively in the
face ring, with the rightmost parameter adjoined first. -/
@[expose] def Complex.Regular (Δ : Complex V) : (d : ℕ) → (Fin d → V → L) → Prop
  | 0, _ => True
  | k + 1, t => Regular Δ k (fun i => t i.succ) ∧
    ∀ p, form (t 0) * p ∈ Δ.reduced (fun i => t i.succ) → p ∈ Δ.reduced (fun i => t i.succ)

theorem Complex.Regular.linear (h : Δ.Regular d θ) : LinearRegular (product L Δ.Edge) d θ := by
  induction d with
  | zero => exact True.intro
  | succ k ih =>
    rw [Complex.Regular] at h
    rw [LinearRegular]
    refine ⟨ih h.1, ?_⟩
    intro x v he
    let t : Fin k → V → L := fun i => θ i.succ
    let φ := Ideal.Quotient.mkₐ L (Δ.reduced t)
    have kill : Δ.ideal L ≤ RingHom.ker φ := by
      intro p hp
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_left hp)
    have ht (i) : φ (form (t i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_right
        (Ideal.subset_span (Set.mem_range_self i)))
    have eq := congrArg (decode Δ φ) he
    change decode Δ φ (product L Δ.Edge (θ 0) x + ∑ i, product L Δ.Edge (t i) (v i)) = _ at eq
    simp only [map_add, map_sum, decode_product φ kill, ht, zero_mul, Finset.sum_const_zero,
      add_zero, map_zero] at eq
    apply (form_mem_iff (Δ := Δ) _).mp
    apply h.2
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul]; exact eq)

#print axioms QuotientData.reduction
#print axioms Complex.Regular.linear

end
end KiwiLean.P26a.FaceRing
