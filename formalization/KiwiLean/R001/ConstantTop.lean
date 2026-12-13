import KiwiLean.R001.McMullenPeriods

/-! A full-dimensional body has a constant positive top coefficient. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set Finset Polynomial
noncomputable section

theorem dimension_eq_ambient_span_top {J : Type*} [Fintype J] {P : Set (J → ℝ)}
    (hn : P.Nonempty)
    (h : Module.finrank ℝ (affineSpan ℝ P).direction = Fintype.card J) :
    affineSpan ℝ P = ⊤ := by
  obtain ⟨x,hx⟩ := hn
  have he : (affineSpan ℝ P).direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_pi ℝ).symm)
  exact (AffineSubspace.eq_iff_direction_eq_of_mem (subset_affineSpan ℝ P hx)
    (AffineSubspace.mem_top ..)).mpr (by simpa only [AffineSubspace.direction_top] using he)

theorem top_index_one {J : Type*} [Fintype J] (P : Set (J → ℝ)) :
    AllFacesMeetLattice P (Fintype.card J) 1 := by
  intro F _ hn hd
  refine ⟨0,?_⟩
  have he : (fun x : J → ℝ ↦ ((1:ℕ):ℝ) • x) '' F = F := by
    simp
  rw [he,dimension_eq_ambient_span_top hn hd]
  trivial

/-- Modify only the top period, which is 1 in full ambient dimension. -/
def topOne (n : ℕ) (M : ℕ → ℕ) (i : ℕ) : ℕ := if i=n then 1 else M i

theorem topOne_admissible {J : Type*} [Fintype J] {P : Set (J → ℝ)}
    (M : ℕ → ℕ) (hM : AdmissibleChain P (Fintype.card J) M) :
    AdmissibleChain P (Fintype.card J) (topOne (Fintype.card J) M) := by
  constructor
  · intro j hj
    by_cases h : j=Fintype.card J
    · subst j
      exact ⟨by simp [topOne],by simpa [topOne] using top_index_one P⟩
    · simpa only [topOne,ite_eq_right h] using hM.1 j hj
  · intro j i hji hi
    by_cases h : i=Fintype.card J
    · subst i
      simp [topOne]
    · have h' : j ≠ Fintype.card J := by omega
      simpa only [topOne,ite_eq_right h,ite_eq_right h'] using hM.2 j i hji hi

theorem periodModel_full_positive (n : ℕ) (hn : 0 < n) (P : Set (Fin n → ℝ))
    (hP : IsRationalPolytope P) (hI : (interior P).Nonempty)
    (M : ℕ → ℕ) (hM : AdmissibleChain P n M) :
    ∃ (E : ℤ → ℚ[X]) (A : ℚ), 0 < A ∧
      (∀ k, (E k).natDegree ≤ n ∧ (E k).coeff n = A) ∧
      (∀ i ≤ n, Function.Periodic (fun k : ℤ ↦ (E k).coeff i) (M i:ℤ)) ∧
      ∀ k : ℕ, 0 < k → (E k).eval (k:ℚ) = (dilatedLattice k P).ncard := by
  have hConv : Convex ℝ P := by
    obtain ⟨V,rfl⟩ := hP
    exact convex_convexHull ℝ _
  have hd : Module.finrank ℝ (affineSpan ℝ P).direction = n := by
    rw [hConv.interior_nonempty_iff_affineSpan_eq_top.mp hI,AffineSubspace.direction_top,
      finrank_top,Module.finrank_pi,Fintype.card_fin]
  have hM' : AdmissibleChain P n (topOne n M) := by
    simpa only [Fintype.card_fin] using
      topOne_admissible M (show AdmissibleChain P (Fintype.card (Fin n)) M from by simpa using hM)
  obtain ⟨E,hEd,hEp,hEe⟩ := mcmullen_periods n P hP n hd (topOne n M) hM'
  let A := (E 0).coeff n
  have hA (k : ℤ) : (E k).coeff n = A := by
    have H : Function.Periodic (fun u : ℤ ↦ (E u).coeff n) (1:ℤ) := by
      simpa [topOne] using hEp n le_rfl
    simpa [zsmul_eq_mul,A] using (H.zsmul k) 0
  have hEval (k : ℕ) (hk : 0 < k) :
      ((dilatedLattice k P).ncard:ℚ) = (monomial n A).eval (k:ℚ) +
        ∑ j ∈ range n, (k:ℚ)^j * (E (k:ℤ)).coeff j := by
    rw [← hEe k hk,eval_eq_sum_range' ((hEd k).trans_lt (Nat.lt_succ_self _)),
      sum_range_succ,eval_monomial,hA]
    have he : ∑ j ∈ range n, (E (k:ℤ)).coeff j * (k:ℚ)^j =
        ∑ j ∈ range n, (k:ℚ)^j * (E (k:ℤ)).coeff j :=
      sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [he,add_comm]
  have hp (j : ℕ) (hj : j < Fintype.card (Fin n)) :
      0 < M j ∧ Function.Periodic (fun k : ℕ ↦ (E (k:ℤ)).coeff j) (M j) := by
    rw [Fintype.card_fin] at hj
    refine ⟨(hM.1 j hj.le).1,fun k ↦ ?_⟩
    change (E ((k+M j:ℕ):ℤ)).coeff j = _
    rw [Int.natCast_add]
    exact (by simpa only [topOne,ite_eq_right hj.ne] using hEp j hj.le :
      Function.Periodic (fun k : ℤ ↦ (E k).coeff j) (M j:ℤ)) k
  have hev : ∀ k : ℕ, 0 < k →
      ((dilatedLattice k P).ncard:ℚ) = (monomial n A).eval (k:ℚ) +
        ∑ j ∈ range (Fintype.card (Fin n)), (k:ℚ)^j * (E (k:ℤ)).coeff j := by
    simpa only [Fintype.card_fin] using hEval
  have hL := leading_degree_of_periodic_count P hP hI
    (by simpa only [Fintype.card_fin] using hn) (monomial n A)
    (fun j k ↦ (E (k:ℤ)).coeff j) M hp hev
  have hPos : 0 < A := by
    simpa only [Fintype.card_fin,coeff_monomial,ite_true] using hL.2
  refine ⟨E,A,hPos,fun k ↦ ⟨hEd k,hA k⟩,?_,hEe⟩
  intro j hj
  by_cases h : j=n
  · subst j
    intro k
    exact (hA _).trans (hA _).symm
  · simpa only [topOne,ite_eq_right h] using hEp j hj

#print axioms periodModel_full_positive
end
end KiwiLean.R001
