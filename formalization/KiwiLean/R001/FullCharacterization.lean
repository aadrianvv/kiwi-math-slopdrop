import KiwiLean.R001.FacetResidues
import KiwiLean.R001.SymmetricPrescription

/-! R001 in both directions: the prescribed integer coefficient functions
and exact face indices, at one common positive scale. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set Finset Polynomial
noncomputable section

/-- Necessity for every full-dimensional rational body. This statement
does not assume symmetry or build the body from the existence construction. -/
theorem prescribed_fluctuations_necessary {J : Type*} [Fintype J] (d : ℕ) (hd : 0 < d)
    (hCard : Fintype.card J = d+1) (P : Set (J → ℝ)) (hP : IsRationalPolytope P)
    (hI : (interior P).Nonempty) (M : ℕ → ℕ) (hM : ∀ i, 0 < M i)
    (hchain : ∀ j i, j ≤ i → M i ∣ M j)
    (hExact : ∀ i ≤ d+1, ∀ k : ℕ, 0 < k → (AllFacesMeetLattice P i k ↔ M i ∣ k))
    (E : ℤ → ℚ[X]) (hE : EhrhartPresentation P (M 0) E) :
    (∀ i ≤ d+1, Function.Periodic (fun k : ℤ ↦ (E k).coeff i - (E 0).coeff i) (M i:ℤ)) ∧
    ∃ c : ℕ → ℚ, (∀ a ∈ Finset.Ico 1 (M d), 0 ≤ c a) ∧
      (∀ k : ℤ, (E k).coeff d - (E 0).coeff d =
        -∑ a ∈ Finset.Ico 1 (M d), c a * integerFacetFraction (M d) a k) ∧
      ((Finset.Ico 1 (M d)).filter (fun a ↦ 0 < c a)).lcm (fun a ↦ M d / (M d).gcd a) = M d := by
  classical
  have hnJ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨L0⟩ := primitive_facet_list_exists hP hI
  obtain ⟨z,hz,hout⟩ := L0.exterior_shift hP
  let Q := (identityLatticeChart J).place (-z) '' P
  let L : PrimitiveFacetList Q := L0.shift z
  have hQ : IsRationalPolytope Q := (identityLatticeChart J).place_rational (-z) hP
  have hQn : Q.Nonempty := (hI.mono interior_subset).image _
  have hPcv : Convex ℝ P := by
    obtain ⟨V,rfl⟩ := hP
    exact convex_convexHull ℝ _
  have hQcv : Convex ℝ Q := hPcv.affine_image ((identityLatticeChart J).place (-z)).toAffineMap
  have hQdim : Module.finrank ℝ (affineSpan ℝ Q).direction = Fintype.card J := by
    change Module.finrank ℝ (affineSpan ℝ ((identityLatticeChart J).place (-z) '' P)).direction = _
    rw [placed_face_finrank,hPcv.interior_nonempty_iff_affineSpan_eq_top.mp hI,
      AffineSubspace.direction_top,finrank_top,Module.finrank_pi]
  have hQI := hQcv.interior_nonempty_iff_affineSpan_eq_top.mpr (dimension_eq_ambient_span_top hQn hQdim)
  have heQ (i : ℕ) (hi : i ≤ d+1) (k : ℕ) (hk : 0 < k) :
      AllFacesMeetLattice Q i k ↔ M i ∣ k :=
    (integral_shift_admissible_iff (-z) P i k).trans (hExact i hi k hk)
  have hMQ : AdmissibleChain Q (Fintype.card J) M := by
    refine ⟨?_,fun j i hji _ ↦ hchain j i hji⟩
    intro i hi
    exact ⟨hM i,(heQ i (by omega) (M i) (hM i)).mpr dvd_rfl⟩
  have hEQ : EhrhartPresentation Q (M 0) E := by
    refine ⟨hE.1,?_⟩
    intro k hk
    rw [hE.2 k hk]
    exact congrArg (fun n : ℕ ↦ (n:ℚ)) ((identityLatticeChart J).place_count (-z) P hk).symm
  obtain ⟨G,hGd,hGp,hGe⟩ := exterior_period_model L hQ hQn
      (fun n _ ↦ mcmullen_periods n) M hMQ hz hout
  have H := periodic_polynomials_unique (M 0) (hM 0) G E
    (whole_period_of_model M hGd hGp (fun i _ ↦ hchain 0 i (Nat.zero_le _))) hEQ.1
    (fun k hk ↦ (hGe k hk).trans (hEQ.2 k hk).symm)
  refine ⟨?_,?_⟩
  · intro i hi k
    rw [← H]
    exact congrArg (· - (G 0).coeff i) (hGp i (by omega) k)
  let d₀ := d-1
  have hD : d₀+1 = d := by dsimp [d₀]; omega
  have hJ' : Fintype.card J = d₀+2 := by omega
  obtain ⟨W,hW,hPhase⟩ := exterior_penultimate_formula L hQ hQn d₀ hJ' M
    (by simpa only [hJ'] using hMQ) hz hout E hEQ
  let l := Finset.univ.lcm fun i ↦ (L.height i).den
  have hLI (k : ℕ) (hk : 0 < k) : l ∣ k ↔ M d ∣ k :=
    (L.facet_index_iff hQI d k hCard hk).symm.trans (heQ d (by omega) k hk)
  have hld : l ∣ M d := (hLI (M d) (hM d)).mpr dvd_rfl
  have hLp : 0 < l := Nat.pos_of_dvd_of_pos hld (hM d)
  have hl : l = M d := Nat.dvd_antisymm hld ((hLI l hLp).mp dvd_rfl)
  have hb (i : Fin L.size) : (L.height i).den ∣ M d := by
    rw [← hl]
    exact Finset.dvd_lcm (mem_univ i)
  obtain ⟨c,hc,hFit,hActive⟩ := group_height_sawtooths (M d) (hM d) L.height W hb hW
  refine ⟨c,hc,?_,hActive.trans hl⟩
  intro k
  simpa only [hD] using (hPhase k).trans (congrArg (fun q : ℚ ↦ -q) (hFit k))

def R001Eligible (d : ℕ) (M : ℕ → ℕ) (g : ℕ → ℤ → ℚ) : Prop :=
  (∀ i < d, Function.Periodic (g i) (M i:ℤ) ∧ g i 0 = 0) ∧
  ∃ c : ℕ → ℚ, (∀ a ∈ Finset.Ico 1 (M d), 0 ≤ c a) ∧
    (∀ k : ℤ, g d k = -∑ a ∈ Finset.Ico 1 (M d), c a * integerFacetFraction (M d) a k) ∧
    ((Finset.Ico 1 (M d)).filter (fun a ↦ 0 < c a)).lcm (fun a ↦ M d / (M d).gcd a) = M d

def R001Realization (d : ℕ) (M : ℕ → ℕ) (g : ℕ → ℤ → ℚ) (symmetric : Bool) : Prop :=
  ∃ (P : Set (HostAxis (d-1) → ℝ)) (E : ℤ → ℚ[X]) (N : ℕ),
    IsRationalPolytope P ∧ Convex ℝ P ∧ (interior P).Nonempty ∧ 0 < N ∧
    (symmetric = true → (fun x : HostAxis (d-1) → ℝ ↦ -x) '' P = P) ∧
    EhrhartPresentation P (M 0) E ∧
    (∀ i ≤ d, ∀ k : ℤ, (E k).coeff i - (E 0).coeff i = (N:ℚ)*g i k) ∧
    ∀ i ≤ d+1, ∀ k : ℕ, 0 < k → (AllFacesMeetLattice P i k ↔ M i ∣ k)

theorem integerFacetFraction_periodic (m r : ℕ) :
    Function.Periodic (integerFacetFraction m r) (m:ℤ) := by
  intro k
  unfold integerFacetFraction
  rw [Int.mul_add,Int.mul_comm (r:ℤ) (m:ℤ),Int.add_mul_emod_self_left]

/-- The full characterization with the same positive scale in all
degrees. The existence direction works with or without a symmetry demand. -/
theorem r001_full_characterization (d : ℕ) (hd : 0 < d) (M : ℕ → ℕ)
    (hM : ∀ i, 0 < M i) (hTop : M (d+1) = 1)
    (hChain : ∀ j i, j ≤ i → M i ∣ M j)
    (g : ℕ → ℤ → ℚ) (symmetric : Bool) :
    R001Realization d M g symmetric ↔ R001Eligible d M g := by
  constructor
  · rintro ⟨P,E,N,hP,_,hI,hN,_,hE,hFit,hIdx⟩
    have hCard : Fintype.card (HostAxis (d-1)) = d+1 := by
      simp only [HostAxis,Fintype.card_sum,Fintype.card_fin]
      omega
    obtain ⟨hper,c,hc,hPhase,hAct⟩ := prescribed_fluctuations_necessary d hd hCard
      P hP hI M hM hChain hIdx E hE
    have hNQ : (0:ℚ) < N := by exact_mod_cast hN
    let a (r : ℕ) := c r / (N:ℚ)
    refine ⟨?_,a,fun r hr ↦ div_nonneg (hc r hr) hNQ.le,?_,?_⟩
    · intro i hi
      constructor
      · intro k
        apply mul_left_cancel₀ hNQ.ne'
        rw [← hFit i hi.le,← hFit i hi.le]
        exact hper i (by omega) k
      · have hh := hFit i hi.le 0
        rw [sub_self] at hh
        exact (mul_eq_zero.mp hh.symm).resolve_left hNQ.ne'
    · intro k
      apply mul_left_cancel₀ hNQ.ne'
      rw [← hFit d le_rfl,hPhase k,mul_neg,Finset.mul_sum]
      congr 1
      apply sum_congr rfl
      intro r _
      simp only [a]
      rw [← mul_assoc,mul_comm (N:ℚ),div_mul_cancel₀ _ hNQ.ne']
    · have hset : (Finset.Ico 1 (M d)).filter (fun r ↦ 0 < a r) =
          (Finset.Ico 1 (M d)).filter (fun r ↦ 0 < c r) := by
        ext r
        simp [a,div_pos_iff_of_pos_right hNQ]
      rw [hset,hAct]
  · rintro ⟨hLo,c,hc,hF,hAct⟩
    let g' (i : ℕ) (k : ℤ) := if i ≤ d then g i k else 0
    have hGper (i : ℕ) : Function.Periodic (g' i) (M i:ℤ) := by
      intro k
      unfold g'
      by_cases hi : i ≤ d
      · rw [ite_eq_left hi,ite_eq_left hi]
        rcases lt_or_eq_of_le hi with hlt | he
        · exact (hLo i hlt).1 k
        · subst i
          rw [hF,hF]
          congr 1
          apply sum_congr rfl
          intro r _
          rw [integerFacetFraction_periodic (M d) r k]
      · simp [hi]
    have hG0 (i : ℕ) : g' i 0 = 0 := by
      unfold g'
      by_cases hi : i ≤ d
      · rw [ite_eq_left hi]
        rcases lt_or_eq_of_le hi with hi | he
        · exact (hLo i hi).2
        · subst i
          simp [hF,integerFacetFraction]
      · simp [hi]
    have hGhigh (i : ℕ) (hi : d < i) : g' i = 0 := by
      funext k
      simp [g',not_le_of_gt hi]
    have hGphase (k : ℤ) : g' d k =
        -∑ r ∈ Finset.Ico 1 (M d), c r * integerFacetFraction (M d) r k := by
      simpa only [g',le_refl,ite_true] using hF k
    obtain ⟨P,E,N,hP,hC,hI,hN,hSym,hE,hFit,hIdx⟩ :=
      symmetric_prescription_exact_indices d hd M hM hTop hChain g' hGper hG0 hGhigh c hc hGphase hAct
    refine ⟨P,E,N,hP,hC,hI,hN,fun _ ↦ hSym,hE,?_,hIdx⟩
    intro i hi k
    simpa only [g',ite_eq_left hi] using hFit i hi k

#print axioms r001_full_characterization
end
end KiwiLean.R001
