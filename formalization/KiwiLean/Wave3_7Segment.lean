import KiwiLean.Wave3_7Periods
import KiwiLean.Wave3_7RationalGraft

/-! The dimension-one case of Wave 3.7, realized by the rational interval
from zero to one over the prescribed constant-coefficient period. -/
namespace KiwiLean.Wave3_7
open Finset Set Polynomial
noncomputable section

/-- The interval `[0, 1/p]` in ambient dimension one. -/
def periodSegment (p : ℕ) : Set (Fin 1 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1/(p : ℝ)}

theorem periodSegment_convex (p : ℕ) : Convex ℝ (periodSegment p) := by
  let f : (Fin 1 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  exact (convex_Icc (0 : ℝ) (1/(p : ℝ))).is_linear_preimage f.isLinear

theorem periodSegment_rational (p : ℕ) (hp : 0 < p) :
    IsRationalPolytope (periodSegment p) := by
  let o : Fin 1 → ℚ := 0
  let e : Fin 1 → ℚ := fun _ => 1/(p : ℚ)
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have he (j : Fin 1) : rationalPoint e j = 1/(p : ℝ) := by simp [e,rationalPoint]
  have ho : rationalPoint o = 0 := by ext j; simp [o,rationalPoint]
  classical
  refine ⟨{o,e},?_⟩
  rw [coe_insert,coe_singleton,image_insert_eq,image_singleton,ho]
  apply Set.Subset.antisymm
  · intro x hx
    rw [convexHull_pair,segment_eq_image_lineMap]
    change 0 ≤ x 0 ∧ x 0 ≤ 1/(p : ℝ) at hx
    let a := x 0 * (p : ℝ)
    refine ⟨a,⟨mul_nonneg hx.1 hp'.le,(le_div_iff₀ hp').mp hx.2⟩,?_⟩
    ext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [AffineMap.lineMap_apply_module,he,a,hp'.ne']
  · apply convexHull_min _ (periodSegment_convex p)
    intro x hx
    rcases (mem_insert_iff.mp hx) with rfl | hx
    · exact ⟨le_rfl,div_nonneg zero_le_one hp'.le⟩
    · have h : x = rationalPoint e := mem_singleton_iff.mp hx
      rw [h]
      exact ⟨by rw [he]; positivity, (he 0).le⟩

theorem periodSegment_fullDimensional (p : ℕ) (hp : 0 < p) :
    (interior (periodSegment p)).Nonempty := by
  let I := (fun x : Fin 1 → ℝ => x 0) ⁻¹' Ioo 0 (1/(p : ℝ))
  have hopen : IsOpen I := isOpen_Ioo.preimage (continuous_apply 0)
  have hsub : I ⊆ periodSegment p := fun _ hx => ⟨hx.1.le,hx.2.le⟩
  have ha : 0 < 1/(p : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr hp)
  have hm : (fun _ : Fin 1 => (1/(p : ℝ))/2) ∈ I := by
    exact ⟨half_pos ha,half_lt_self ha⟩
  exact ⟨_,interior_maximal hsub hopen hm⟩

/-- The lattice points of the dilated segment are the integers
from zero to the natural quotient `k/p`, inclusive. -/
theorem periodSegment_count (p k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    (dilatedLattice k (periodSegment p)).ncard = k/p+1 := by
  have pp : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have kp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmember (z : Fin 1 → ℤ) :
      z ∈ dilatedLattice k (periodSegment p) ↔ 0 ≤ z 0 ∧ (z 0).toNat ≤ k/p := by
    change (0 ≤ (k : ℝ)⁻¹*(z 0 : ℝ) ∧ (k : ℝ)⁻¹*(z 0 : ℝ) ≤ 1/(p : ℝ)) ↔ _
    rw [mul_nonneg_iff_of_pos_left (inv_pos.mpr kp)]
    constructor
    · intro hz
      have hh := (le_div_iff₀ pp).mp hz.2
      have hh' : (z 0 : ℝ)*(p : ℝ) ≤ (k : ℝ) := by
        have hquot : ((z 0 : ℝ)*(p : ℝ))/(k : ℝ) ≤ 1 := by
          simpa [div_eq_inv_mul,mul_left_comm,mul_comm,mul_assoc] using hh
        simpa only [one_mul] using (div_le_iff₀ kp).mp hquot
      refine ⟨by exact_mod_cast hz.1,(Nat.le_div_iff_mul_le hp).mpr ?_⟩
      have hn : (0 : ℤ) ≤ z 0 := by exact_mod_cast hz.1
      have he : (((z 0).toNat : ℕ) : ℝ) = (z 0 : ℝ) := by
        rw [← Int.cast_natCast,Int.toNat_of_nonneg hn]
      exact_mod_cast (show (((z 0).toNat : ℕ) : ℝ)*(p : ℝ) ≤ (k : ℝ) by rw [he]; exact hh')
    · intro hz
      have he : (((z 0).toNat : ℕ) : ℝ) = (z 0 : ℝ) := by
        rw [← Int.cast_natCast,Int.toNat_of_nonneg hz.1]
      refine ⟨by exact_mod_cast hz.1,?_⟩
      apply (le_div_iff₀ pp).mpr
      have hh : (z 0 : ℝ)*(p : ℝ) ≤ (k : ℝ) := by
        rw [← he]
        exact_mod_cast (Nat.le_div_iff_mul_le hp).mp hz.2
      have hh' := (div_le_iff₀ kp).mpr (show (z 0 : ℝ)*(p : ℝ) ≤ 1*(k : ℝ) by simpa only [one_mul] using hh)
      simpa [div_eq_inv_mul,mul_left_comm,mul_comm,mul_assoc] using hh'
  let e : dilatedLattice k (periodSegment p) ≃ Fin (k/p+1) := {
    toFun := fun z => ⟨(z.val 0).toNat,Nat.lt_succ_of_le ((hmember _).mp z.property).2⟩
    invFun := fun n => ⟨fun _ => (n.val : ℤ),(hmember _).mpr ⟨Int.natCast_nonneg _,by
      simpa using Nat.le_of_lt_succ n.isLt⟩⟩
    left_inv := fun z => by
      apply Subtype.ext
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact Int.toNat_of_nonneg ((hmember _).mp z.property).1
    right_inv := fun n => by ext; simp }
  rw [← Nat.card_coe_set_eq,Nat.card_congr e,Nat.card_fin]

private def segmentPhase (p k : ℕ) : ℚ := 1-((k%p:ℕ):ℚ)/p

private theorem segmentPhase_periods (p : ℕ) (hp : 0 < p) (t : ℕ) :
    (∀ k, segmentPhase p (k+t) = segmentPhase p k) ↔ p ∣ t := by
  have pp : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  constructor
  · intro he
    have hh := he 0
    simp only [segmentPhase,zero_add,Nat.zero_mod,Nat.cast_zero,zero_div,sub_zero] at hh
    have hz : ((t%p:ℕ):ℚ)/(p:ℚ) = 0 := by linarith
    have hf : ((t%p:ℕ):ℚ) = 0 := (div_eq_zero_iff.mp hz).resolve_right pp.ne'
    exact Nat.dvd_iff_mod_eq_zero.mpr (by exact_mod_cast hf)
  · rintro ⟨m,rfl⟩ k
    simp [segmentPhase,Nat.add_mul_mod_self_left]

/-- Every positive period for the constant Ehrhart coefficient is
realized by a full-dimensional rational interval. The leading
coefficient is the positive constant `1/p`. -/
theorem periodSegment_hasPeriodSequence (p : ℕ → ℕ) (hp : 0 < p 0) :
    HasPeriodSequence (periodSegment (p 0)) 1 p := by
  let q := p 0
  have qq : (0 : ℚ) < q := Nat.cast_pos.mpr hp
  let B : ℚ[X] := C (1/(q : ℚ))*X
  refine period_sequence_of_count _ 1 p B (fun _ => segmentPhase q) ?_ ?_ ?_ ?_
  · intro j hj t
    have h : j=0 := by omega
    subst j
    exact segmentPhase_periods q hp t
  · intro k hk
    rw [periodSegment_count _ _ hp hk,sum_range_one]
    have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.mod_add_div k q)
    push_cast at h
    simp [B,segmentPhase]
    field_simp
    linarith only [h]
  · simp [B,one_div,qq.ne']
  · simp [B,one_div,qq]

theorem realize_period_sequence_dimension_one (p : ℕ → ℕ) (hp : 0 < p 0) :
    ∃ K : Set (Fin 1 → ℝ), Convex ℝ K ∧ IsRationalPolytope K ∧ (interior K).Nonempty ∧
      HasPeriodSequence K 1 p :=
  ⟨periodSegment (p 0),periodSegment_convex _,periodSegment_rational _ hp,
    periodSegment_fullDimensional _ hp,periodSegment_hasPeriodSequence p hp⟩

#print axioms periodSegment_count
#print axioms realize_period_sequence_dimension_one
end
end KiwiLean.Wave3_7
