import KiwiLean.R001.FacetPhases

/-! Gathering the primitive facet phases by their exact rational residues. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set Finset Polynomial
noncomputable section

theorem residue_den_dvd (m r k : ℕ) (hm : 0 < m) :
    m / m.gcd r ∣ k ↔ m ∣ r*k := by
  let g := m.gcd r
  let a := m/g
  let b := r/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have ha : g*a = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m r)
  have hb : g*b = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right m r)
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  change a ∣ k ↔ m ∣ r*k
  conv_rhs => rw [← ha,← hb,mul_assoc,Nat.mul_dvd_mul_iff_left hg]
  exact ⟨fun h ↦ h.trans (dvd_mul_left k b),fun h ↦ hab.dvd_of_dvd_mul_left h⟩

theorem primitive_height_residue (m : ℕ) (hm : 0 < m) (b : ℚ) (hb : b.den ∣ m) :
    ∃ r : ℕ, r < m ∧
      (∀ k : ℤ, Int.fract (b*k) = integerFacetFraction m r k) ∧
      b.den = m / m.gcd r := by
  obtain ⟨z,hz⟩ := (rat_nat_mul_int_iff b m hm).mpr hb
  have hmZ : (0:ℤ) < m := by exact_mod_cast hm
  have hmQ : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  let r := (z % (m:ℤ)).toNat
  have hnr : (0:ℤ) ≤ z % (m:ℤ) := Int.emod_nonneg _ hmZ.ne'
  have hrZ : (r:ℤ) = z % (m:ℤ) := Int.toNat_of_nonneg hnr
  have hr : r < m := by
    have H := Int.emod_lt_of_pos z hmZ
    rw [← hrZ] at H
    exact_mod_cast H
  let q := z / (m:ℤ)
  have he : z = (r:ℤ) + q*(m:ℤ) := by
    rw [hrZ,Int.emod_add_ediv_mul]
  have hRep : b = (r:ℚ)/(m:ℚ) + (q:ℚ) := by
    apply mul_right_cancel₀ hmQ
    rw [add_mul,div_mul_cancel₀ _ hmQ,mul_comm b (m:ℚ),hz]
    exact_mod_cast he
  have phase (k : ℤ) : Int.fract (b*k) = integerFacetFraction m r k := by
    rw [hRep,add_mul,← Int.cast_mul,Int.fract_add_intCast]
    rw [div_mul_eq_mul_div,← Int.cast_natCast,← Int.cast_mul,Int.fract_div_intCast_eq_div_intCast_mod]
    rfl
  have eqD (k : ℕ) (hk : 0 < k) : b.den ∣ k ↔ m / m.gcd r ∣ k := by
    rw [residue_den_dvd m r k hm]
    have hZ : Int.fract (b*(k:ℚ)) = 0 ↔ b.den ∣ k := by
      rw [← rat_nat_mul_int_iff b k hk]
      constructor
      · intro hh
        exact ⟨⌊b*(k:ℚ)⌋,(mul_comm _ _).trans (floor_cast_eq_of_fract_zero _ hh).symm⟩
      · rintro ⟨v,hv⟩
        rw [mul_comm b (k:ℚ),hv,Int.fract_intCast]
    have h' := phase (k:ℤ)
    rw [Int.cast_natCast,integerFacetFraction_nat,facetFraction] at h'
    rw [← hZ,h',div_eq_zero_iff,or_iff_left hmQ]
    simp only [Nat.cast_eq_zero,Nat.dvd_iff_mod_eq_zero]
  have hp : 0 < m / m.gcd r := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m r))
    (Nat.gcd_pos_of_pos_left _ hm)
  exact ⟨r,hr,phase,Nat.dvd_antisymm ((eqD _ hp).mpr dvd_rfl)
    ((eqD _ b.den_pos).mp dvd_rfl)⟩

/-- Merge equal residues without losing any active denominator, since
every contributing facet weight is strictly positive. -/
theorem group_height_sawtooths {I : Type*} [Fintype I] (m : ℕ) (hm : 0 < m)
    (b W : I → ℚ) (hb : ∀ i, (b i).den ∣ m) (hW : ∀ i, 0 < W i) :
    ∃ c : ℕ → ℚ, (∀ r ∈ Finset.Ico 1 m, 0 ≤ c r) ∧
      (∀ k : ℤ, ∑ i, W i * Int.fract (b i*k) =
        ∑ r ∈ Finset.Ico 1 m, c r * integerFacetFraction m r k) ∧
      ((Finset.Ico 1 m).filter (fun r ↦ 0 < c r)).lcm (fun r ↦ m / m.gcd r) =
        (Finset.univ.lcm fun i ↦ (b i).den) := by
  classical
  choose r hr hphase hd using fun i ↦ primitive_height_residue m hm (b i) (hb i)
  let c (a : ℕ) := ∑ i ∈ (Finset.univ : Finset I).filter (fun i ↦ r i = a), W i
  have hc (a : ℕ) : 0 ≤ c a :=
    sum_nonneg fun i _ ↦ (hW i).le
  have hpos (a : ℕ) : 0 < c a ↔ ∃ i, r i = a := by
    constructor
    · intro h
      by_contra! hh
      have he : (Finset.univ : Finset I).filter (fun i ↦ r i = a) = ∅ := by
        ext i
        simp [hh]
      simp [c,he] at h
    · rintro ⟨i,hi⟩
      exact sum_pos (fun j _ ↦ hW j) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine ⟨c,fun a _ ↦ hc a,?_,?_⟩
  · intro k
    have H := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset I)) (t := range m) (g := r)
      (fun i _ ↦ mem_range.mpr (hr i)) (fun i ↦ W i * integerFacetFraction m (r i) k)
    have hcomp (a : ℕ) :
        ∑ i ∈ (Finset.univ : Finset I).filter (fun i ↦ r i = a),
          W i * integerFacetFraction m (r i) k =
          c a * integerFacetFraction m a k := by
      simp only [c,Finset.sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    simp_rw [hcomp] at H
    have hRange : range m = insert 0 (Finset.Ico 1 m) := by
      ext a
      simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ico]
      omega
    rw [hRange,sum_insert (by simp : 0 ∉ Finset.Ico 1 m)] at H
    have hz : integerFacetFraction m 0 k = 0 := by simp [integerFacetFraction]
    simpa only [hz,mul_zero,zero_add,hphase] using H.symm
  · apply Nat.dvd_antisymm
    · rw [Finset.lcm_dvd_iff]
      intro a ha
      obtain ⟨i,hi⟩ := (hpos a).mp (mem_filter.mp ha).2
      rw [← hi,← hd i]
      exact Finset.dvd_lcm (Finset.mem_univ i)
    · rw [Finset.lcm_dvd_iff]
      intro i _
      rw [hd]
      by_cases h : r i = 0
      · simp [h,Nat.div_self hm]
      · exact Finset.dvd_lcm (mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega,hr i⟩,(hpos _).mpr ⟨i,rfl⟩⟩)

#print axioms group_height_sawtooths
#print axioms primitive_height_residue
end
end KiwiLean.R001
