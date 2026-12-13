import KiwiLean.R001.ChartAffineLattice
import KiwiLean.R001.PrimitiveFacetList

/-! A rational affine plane can be peeled off without changing the horizontal
dilation. Its vertical lattice condition accounts for the residue gate. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set Polynomial
noncomputable section

variable {J K : Type*} [Fintype J] [Fintype K]

theorem primitive_plane_chart (f : (J → ℤ) →ₗ[ℤ] ℤ) (hf : Function.Surjective f)
    (F : Set (J → ℝ)) (hF : IsRationalPolytope F) (b : ℚ)
    (hplane : ∀ x ∈ F, realHeight f x = (b:ℝ)) :
    ∃ (d : ℕ) (e : (J → ℤ) ≃ₗ[ℤ] Option (Fin d) → ℤ) (Q : Set (Fin d → ℝ)),
      Fintype.card J = d+1 ∧ IsRationalPolytope Q ∧
      extendIntegralEquiv ℝ e '' F = heightGraph (b:ℝ) 1 '' Q := by
  obtain ⟨d,e,_,he⟩ := primitive_real_coordinates f hf
  let L := extendIntegralEquiv ℝ e
  let P := projectScaled ℝ (1:ℝ) (K := Fin d)
  let Q := P '' (L '' F)
  have hc : Fintype.card J = d+1 := by
    simpa [Module.finrank_pi,Nat.add_comm] using L.finrank_eq
  have hQ : IsRationalPolytope Q := by
    simpa only [Rat.cast_one] using projectAfter_rational e 1 hF
  refine ⟨d,e,Q,hc,hQ,?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨P (L x),⟨L x,⟨x,hx,rfl⟩,rfl⟩,?_⟩
    funext j
    cases j with
    | none => exact ((he x).trans (hplane x hx)).symm
    | some j => simp [L,P,projectScaled]
  · rintro ⟨q,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    refine ⟨x,hx,funext fun j ↦ ?_⟩
    cases j with
    | none => exact (he x).trans (hplane x hx)
    | some j => simp [L,P,projectScaled]

omit [Fintype K] in
theorem mem_lattice_graph (Q : Set (K → ℝ)) (b : ℝ)
    (k : ℕ) (hk : 0 < k) (z : Option K → ℤ) :
    z ∈ dilatedLattice k (heightGraph b 1 '' Q) ↔
      (z none:ℝ) = (k:ℝ)*b ∧ (fun j ↦ z (some j)) ∈ dilatedLattice k Q := by
  have hk' : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  constructor
  · rintro ⟨x,hx,he⟩
    have H := congrFun he none
    change b = (k:ℝ)⁻¹*(z none:ℝ) at H
    constructor
    · rw [H,← mul_assoc,mul_inv_cancel₀ hk',one_mul]
    · have hq : (k:ℝ)⁻¹ • castPoint (fun j ↦ z (some j)) = x := by
        funext j
        have h := congrFun he (some j)
        change 1*x j = (k:ℝ)⁻¹*(z (some j):ℝ) at h
        simpa [castPoint,Pi.smul_apply,smul_eq_mul] using h.symm
      change (k:ℝ)⁻¹ • castPoint (fun j ↦ z (some j)) ∈ Q
      rwa [hq]
  · rintro ⟨hb,hx⟩
    refine ⟨_,hx,funext fun o ↦ ?_⟩
    cases o with
    | none =>
      change b = (k:ℝ)⁻¹*(z none:ℝ)
      rw [hb,← mul_assoc,inv_mul_cancel₀ hk',one_mul]
    | some j =>
      change 1*((k:ℝ)⁻¹ * (z (some j):ℝ)) = _
      rw [one_mul]
      rfl

omit [Fintype K] in
theorem graph_lattice_count (Q : Set (K → ℝ)) (b : ℚ) (k : ℕ) (hk : 0 < k) :
    (dilatedLattice k (heightGraph (b:ℝ) 1 '' Q)).ncard =
      if b.den ∣ k then (dilatedLattice k Q).ncard else 0 := by
  classical
  by_cases hb : b.den ∣ k
  · obtain ⟨v,hv⟩ := (rat_nat_mul_int_iff b k hk).mpr hb
    have hvR : (v:ℝ) = (k:ℝ)*(b:ℝ) := by exact_mod_cast hv.symm
    let eqv : dilatedLattice k (heightGraph (b:ℝ) 1 '' Q) ≃ dilatedLattice k Q :=
      { toFun := fun z ↦ ⟨fun j ↦ z.val (some j),((mem_lattice_graph Q b k hk z.val).mp z.property).2⟩
        invFun := fun w ↦ ⟨fun o ↦ o.elim v w.val,
          (mem_lattice_graph Q b k hk _).mpr ⟨hvR,w.property⟩⟩
        left_inv := by
          intro z
          have hz := ((mem_lattice_graph Q b k hk z.val).mp z.property).1
          apply Subtype.ext
          funext o
          cases o with
          | none =>
            change v = z.val none
            exact_mod_cast hvR.trans hz.symm
          | some j => rfl
        right_inv := fun _ ↦ rfl }
    have hh := Nat.card_congr eqv
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at hh
    simpa only [ite_eq_left hb] using hh
  · have he : dilatedLattice k (heightGraph (b:ℝ) 1 '' Q) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hz' := ((mem_lattice_graph Q b k hk z).mp hz).1
      exact hb ((rat_nat_mul_int_iff b k hk).mp ⟨z none,by exact_mod_cast hz'.symm⟩)
    simp [he,hb]

/-- Every dilation of a polytope in a primitive rational affine plane is
counted by its horizontal model, gated by the denominator of its height. -/
theorem primitive_plane_counts (f : (J → ℤ) →ₗ[ℤ] ℤ) (hf : Function.Surjective f)
    (F : Set (J → ℝ)) (hF : IsRationalPolytope F) (b : ℚ)
    (hplane : ∀ x ∈ F, realHeight f x = (b:ℝ)) :
    ∃ (d : ℕ) (e : (J → ℤ) ≃ₗ[ℤ] Option (Fin d) → ℤ) (Q : Set (Fin d → ℝ)),
      Fintype.card J = d+1 ∧ IsRationalPolytope Q ∧
      extendIntegralEquiv ℝ e '' F = heightGraph (b:ℝ) 1 '' Q ∧
      ∀ k : ℕ, 0 < k →
        (dilatedLattice k F).ncard = if b.den ∣ k then (dilatedLattice k Q).ncard else 0 := by
  obtain ⟨d,e,Q,hd,hQ,he⟩ := primitive_plane_chart f hf F hF b hplane
  refine ⟨d,e,Q,hd,hQ,he,?_⟩
  intro k hk
  have H := Nat.card_congr (normalizedLatticeEquiv e k F)
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at H
  rw [H]
  change (dilatedLattice k (extendIntegralEquiv ℝ e '' F)).ncard = _
  rw [he,graph_lattice_count Q b k hk]

/-- The gate is defined on all integers, preserving the negative
constituents as well as positive lattice counts. -/
def gateProfile (v : ℕ) (E : ℤ → ℚ[X]) (k : ℤ) : ℚ[X] :=
  if (v:ℤ) ∣ k then E k else 0

theorem gateProfile_coeff_periodic (v : ℕ) (E : ℤ → ℚ[X]) (j : ℕ) (t : ℤ)
    (ht : (v:ℤ) ∣ t) (hE : Function.Periodic (fun k : ℤ ↦ (E k).coeff j) t) :
    Function.Periodic (fun k : ℤ ↦ (gateProfile v E k).coeff j) t := by
  intro k
  have he : (v:ℤ) ∣ k+t ↔ (v:ℤ) ∣ k := ⟨fun h ↦ (dvd_add_left ht).mp h,fun h ↦ dvd_add h ht⟩
  have hp : (E (k+t)).coeff j = (E k).coeff j := hE k
  change (gateProfile v E (k+t)).coeff j = (gateProfile v E k).coeff j
  simp only [gateProfile,he]
  split_ifs
  · exact hp
  · rfl

theorem plane_profile_eval
    (e : (J → ℤ) ≃ₗ[ℤ] Option K → ℤ) (F : Set (J → ℝ)) (Q : Set (K → ℝ))
    (b : ℚ) (he : extendIntegralEquiv ℝ e '' F = heightGraph (b:ℝ) 1 '' Q)
    (E : ℤ → ℚ[X]) (hE : ∀ k : ℕ, 0 < k → (E k).eval (k:ℚ) = (dilatedLattice k Q).ncard)
    (k : ℕ) (hk : 0 < k) :
    (gateProfile b.den E k).eval (k:ℚ) = (dilatedLattice k F).ncard := by
  have H := Nat.card_congr (normalizedLatticeEquiv e k F)
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at H
  rw [H]
  change ((gateProfile b.den E k).eval (k:ℚ)) =
    (↑(dilatedLattice k (extendIntegralEquiv ℝ e '' F)).ncard:ℚ)
  rw [he,graph_lattice_count Q b k hk]
  unfold gateProfile
  simp only [Int.natCast_dvd_natCast]
  split_ifs with h
  · exact hE k hk
  · simp

#print axioms gateProfile_coeff_periodic
#print axioms plane_profile_eval
#print axioms primitive_plane_counts
end
end KiwiLean.R001
