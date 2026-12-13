import KiwiLean.R001.AssemblyCounts

/-! A common-scale certificate that preserves literal cut offsets and one
specified extra cap per requested nontrivial lower index. -/
namespace KiwiLean.R001
open Finset Polynomial
noncomputable section

/-- Clear all nonnegative weights by one positive integer. The equality
holds term by term, so a specified positive request cannot disappear. -/
theorem clear_tagged_weights {T : Type*} (l : List (ℚ × T))
    (hl : ∀ t ∈ l, 0 ≤ t.1) :
    ∃ (D : ℕ) (mult : ℚ → ℕ), 0 < D ∧
      ∀ t ∈ l, (mult t.1 : ℚ) = (D : ℚ) * t.1 := by
  let D := (l.map fun t => t.1.den).prod
  have hD : 0 < D := List.prod_pos (fun p hp => by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
    exact t.1.den_pos)
  let mult (q : ℚ) : ℕ := D / q.den * q.num.toNat
  refine ⟨D,mult,hD,?_⟩
  intro t ht
  have Hdvd : t.1.den ∣ D := List.dvd_prod (List.mem_map.mpr ⟨t,ht,rfl⟩)
  have H := Nat.div_mul_cancel Hdvd
  have Hq : (↑(D / t.1.den) : ℚ) * (t.1.den : ℚ) = D := by exact_mod_cast H
  have hnum : (t.1.num.toNat : ℚ) = t.1.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hl t ht))
  have hden : (t.1.den : ℚ) ≠ 0 := by exact_mod_cast t.1.den_ne_zero
  have hq : (t.1.num : ℚ) = t.1.den * t.1 :=
    ((div_eq_iff hden).mp (Rat.num_div_den _)).trans (mul_comm ..)
  simp only [mult,Nat.cast_mul,hnum,hq,← mul_assoc,Hq]

/-- The arithmetic of the unit plus cap of prescribed denominator `p`. -/
def UnitCapData (n i p : ℕ) (E : ℕ → ℚ[X]) : Prop :=
  (∀ k, E (k+p)=E k) ∧ (∀ k j, i < j → (E k).coeff j = 0) ∧
    ∃ S : ℚ[X], ∀ k, (Nat.card (KiwiLean.Wave3_7.Wedge (n+1) 1 p 1 k
      (fun _ : Fin i ↦ 1) (fun _ ↦ 1)) : ℚ) =
        S.eval (k : ℚ) + (E k).eval (k : ℚ)

theorem exact_marker_exists (n i p : ℕ) (hp : 2 ≤ p) :
    ∃ E, UnitCapData n i p E := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨S,E,hep,hez,_,hew⟩ := weightedPlus_split n i p 1 (by decide) 1
  exact ⟨E,hep,hez,S,hew⟩

private theorem residue_period (E : ℕ → ℚ[X]) {m p j : ℕ}
    (h : Function.Periodic E p) (hd : p ∣ m) : Function.Periodic (ofResidues E j) m := by
  obtain ⟨q,rfl⟩ := hd
  intro k
  have hh := h.nsmul q k
  change E (k+q*p) = E k at hh
  simp [ofResidues,mul_comm p q,hh]

/-- Multiplicities are explicit for each active cut and for each required
unit cap. They are separate from the terms correcting lower degrees,
so neither cancellation nor coincident profiles can erase a marker. -/
theorem tagged_assembly (d : ℕ) (m : ℕ → ℕ) (hm : ∀ j, 0 < m j)
    (chain : ∀ j i, j ≤ i → m i ∣ m j)
    (target : Profile) (hperiod : ∀ j, Function.Periodic (target j) (m j))
    (hzero : ∀ j, target j 0 = 0) (hhigh : ∀ j, d < j → target j = 0)
    (c : ℕ → ℚ) (hc : ∀ r ∈ Ico 1 (m d), 0 ≤ c r)
    (hfacet : ∀ k, target d k = -∑ r ∈ Ico 1 (m d), c r * facetFraction (m d) r k) :
    ∃ (C D : ℕ) (cuts : ℕ → ℕ) (E : ℕ → ℕ → ℚ[X]) (l : List (ℕ × Profile)),
      0 < C ∧ 0 < D ∧
      (∀ r ∈ Ico 1 (m d), 0 < cuts r ↔ 0 < c r) ∧
      (∀ i ∈ (range d).filter (fun i ↦ 2 ≤ m i), UnitCapData (d+1-i-2) i (m i) (E i)) ∧
      (∀ t ∈ l, t.2 ∈ lowerCapProfiles (d+1) m) ∧
      (l.map (fun t ↦ (t.1:ℚ) • t.2)).sum +
        (D:ℚ) • ((∑ r ∈ Ico 1 (m d), (cuts r:ℚ) • ofResidues (signedCutPolynomial d (m d) r)) +
          ∑ i ∈ (range d).filter (fun i ↦ 2 ≤ m i), ofResidues (E i)) =
        ((D*C:ℕ):ℚ) • target := by
  classical
  let R := Ico 1 (m d)
  let I := (range d).filter (fun i ↦ 2 ≤ m i)
  let W (r : ℕ) := ofResidues (signedCutPolynomial d (m d) r)
  let A (r : ℕ) := c r / cutAmplitude d (m d) r
  let L := R.toList.map (fun r ↦ (A r,r))
  have hA (r : ℕ) (hr : r ∈ R) : 0 < cutAmplitude d (m d) r :=
    cutAmplitude_pos d (m d) r (hm d) (mem_Ico.mp hr).2
  obtain ⟨C,mult,hC,hclear⟩ := clear_tagged_weights L (by
    intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    have hr' : r ∈ R := mem_toList.mp hr
    exact div_nonneg (hc r hr') (hA r hr').le)
  let cuts (r : ℕ) := mult (A r)
  have hcuts (r : ℕ) (hr : r ∈ R) : (cuts r : ℚ) = (C:ℚ) * A r :=
    hclear (A r,r) (List.mem_map.mpr ⟨r,mem_toList.mpr hr,rfl⟩)
  have hpos (r : ℕ) (hr : r ∈ R) : 0 < cuts r ↔ 0 < c r := by
    rw [← Nat.cast_pos (α := ℚ), hcuts r hr,
      mul_pos_iff_of_pos_left (by exact_mod_cast hC), div_pos_iff_of_pos_right (hA r hr)]
  have hex (i : ℕ) : ∃ E, i ∈ I → UnitCapData (d+1-i-2) i (m i) E := by
    by_cases hi : i ∈ I
    · obtain ⟨E,hE⟩ := exact_marker_exists (d+1-i-2) i (m i) (mem_filter.mp hi).2
      exact ⟨E,fun _ ↦ hE⟩
    · exact ⟨0,fun h ↦ False.elim (hi h)⟩
  choose E hE using hex
  let first : Profile := (∑ r ∈ R, (cuts r:ℚ) • W r) + ∑ i ∈ I, ofResidues (E i)
  have hfirst0 (j : ℕ) : first j 0 = 0 := by
    simp [first,W,ofResidues,Finset.sum_apply]
  have hcutper (j r : ℕ) : Function.Periodic (W r j) (m j) := by
    by_cases hj : j ≤ d
    · exact residue_period _ (signedCut_periodic d (m d) r) (chain j d hj)
    · intro k
      simp [W,ofResidues,signedCut_above d (m d) r _ j (by omega : d < j)]
  have hmarkerper (i : ℕ) (hi : i ∈ I) (j : ℕ) :
      Function.Periodic (ofResidues (E i) j) (m j) := by
    by_cases hj : j ≤ i
    · exact residue_period _ (hE i hi).1 (chain j i hj)
    · intro k
      simp [ofResidues,(hE i hi).2.1 _ _ (by omega : i < j)]
  have hfirstper (j : ℕ) : Function.Periodic (first j) (m j) := by
    intro k
    simp only [first,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    congr 1
    · exact sum_congr rfl fun r _ ↦ by rw [hcutper j r k]
    · exact sum_congr rfl fun i hi ↦ hmarkerper i hi j k
  have hfirst_high (j : ℕ) (hj : d ≤ j) : ((C:ℚ) • target) j = first j := by
    funext k
    have hmarkers : (∑ i ∈ I, ofResidues (E i)) j k = 0 := by
      simp only [Finset.sum_apply]
      apply sum_eq_zero
      intro i hi
      have hid : i < d := mem_range.mp (mem_filter.mp hi).1
      simp [ofResidues,(hE i hi).2.1 _ _ (by omega : i < j)]
    simp only [first,Pi.add_apply]
    rw [hmarkers,add_zero]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rcases lt_or_eq_of_le hj with hj' | rfl
    · simp [W,ofResidues, hhigh _ hj', signedCut_above d (m d) _ _ _ hj']
    · rw [hfacet, mul_neg,Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply sum_congr rfl
      intro r hr
      have hrm := (mem_Ico.mp hr).2
      simp only [W,ofResidues]
      rw [signedCut_top d (m d) r k (hm d) hrm.le, hcuts r hr]
      dsimp [A]
      field_simp [(hA r hr).ne']
  have hscaledper (j : ℕ) : Function.Periodic (((C:ℚ) • target) j) (m j) :=
    fun k ↦ by simp only [Pi.smul_apply,smul_eq_mul,hperiod j k]
  obtain ⟨D,l,hD,hl,he⟩ := lowerCaps_integral_relative (d+1) m hm chain first
    ((C:ℚ) • target) hfirstper hscaledper hfirst0 (by simp [hzero])
    (fun j hj ↦ hfirst_high j (by omega))
  refine ⟨C,D,cuts,E,l,hC,hD,hpos,hE,hl,?_⟩
  simpa only [smul_smul,Nat.cast_mul] using he

#print axioms tagged_assembly
end
end KiwiLean.R001
