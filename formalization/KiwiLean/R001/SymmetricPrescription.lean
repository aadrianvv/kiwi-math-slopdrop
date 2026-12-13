import KiwiLean.R001.IntegerProfiles

/-! Translate the checked integral symmetry center to the origin while
preserving the whole lattice count and all exact face index tests. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set Polynomial
noncomputable section

variable {J : Type*}

private def idChart (J : Type*) : LatticeLinearEquiv J where
  integer := LinearEquiv.refl ℤ _
  rational := LinearEquiv.refl ℚ _
  real := LinearEquiv.refl ℝ _
  int_cast := fun _ ↦ rfl
  rat_cast := fun _ ↦ rfl

private def shift (v : J → ℤ) := (idChart J).place v

private theorem shift_apply (v : J → ℤ) (x : J → ℝ) :
    shift v x = castPoint v + x := rfl

private theorem castPoint_neg (v : J → ℤ) :
    castPoint (-v) = -castPoint v := by funext j; simp [castPoint]

private theorem shift_inverse_image (v : J → ℤ) (F : Set (J → ℝ)) :
    shift (-v) '' (shift v '' F) = F := by
  rw [Set.image_image]
  have eq (x : J → ℝ) : shift (-v) (shift v x) = x := by
    rw [shift_apply,shift_apply,castPoint_neg]
    abel
  simp only [eq,image_id']

private theorem shift_has_interior {P : Set (J → ℝ)} (v : J → ℤ) (h : (interior P).Nonempty) :
    (interior (shift v '' P)).Nonempty := by
  let e : (J → ℝ) ≃ₜ (J → ℝ) := {
    toEquiv := (shift v).toEquiv
    continuous_toFun := by
      change Continuous (fun x : J → ℝ ↦ castPoint v + x)
      fun_prop
    continuous_invFun := by
      change Continuous (fun x : J → ℝ ↦ (shift v).symm x)
      have eq (x : J → ℝ) : (shift v).symm x = x - castPoint v :=
        (idChart J).place_symm_apply v x
      simp only [eq]
      fun_prop }
  change (interior (e '' P)).Nonempty
  rw [← e.image_interior]
  exact h.image _

private theorem shift_index_forward [Fintype J] {P : Set (J → ℝ)} (v : J → ℤ)
    (i k : ℕ) (h : AllFacesMeetLattice P i k) : AllFacesMeetLattice (shift v '' P) i k := by
  intro F hF hn hdim
  have ht := placed_exposed (idChart J) (-v) hF
  change IsExposed ℝ (shift (-v) '' (shift v '' P)) (shift (-v) '' F) at ht
  rw [shift_inverse_image] at ht
  have hfRank := (placed_face_finrank (idChart J) (-v) F).trans hdim
  exact (placed_span_index_iff (idChart J) (-v) F k).mp
    (h (shift (-v) '' F) ht (hn.image _) hfRank)

private theorem shift_index_iff [Fintype J] (P : Set (J → ℝ)) (v : J → ℤ) (i k : ℕ) :
    AllFacesMeetLattice (shift v '' P) i k ↔ AllFacesMeetLattice P i k := by
  constructor
  · intro h
    have hh := shift_index_forward (-v) i k h
    rwa [shift_inverse_image] at hh
  · exact shift_index_forward v i k

private theorem translate_to_origin (w : J → ℤ) (P : Set (J → ℝ))
    (h : centralReflect (2 • w) '' P = P) :
    (fun x : J → ℝ ↦ -x) '' (shift (-w) '' P) = shift (-w) '' P := by
  conv_rhs => rw [← h,Set.image_image]
  rw [Set.image_image]
  congr 1
  funext x
  rw [shift_apply,shift_apply,centralReflect_apply,castPoint_neg]
  have hh : castPoint ((2:ℕ) • w) = castPoint w + castPoint w := by
    funext j
    simp [castPoint,two_mul]
  rw [hh]
  abel

/-- All centered integer-periodic profiles and exact indices are achieved
even with a rational polytope symmetric about the origin. -/
theorem symmetric_prescription_exact_indices (d : ℕ) (hd : 0 < d)
    (m : ℕ → ℕ) (hm : ∀ j, 0 < m j) (htop : m (d+1) = 1)
    (chain : ∀ j i, j ≤ i → m i ∣ m j)
    (target : ℕ → ℤ → ℚ) (hperiod : ∀ j, Function.Periodic (target j) (m j:ℤ))
    (hzero : ∀ j, target j 0 = 0) (hhigh : ∀ j, d < j → target j = 0)
    (c : ℕ → ℚ) (hc : ∀ r ∈ Finset.Ico 1 (m d), 0 ≤ c r)
    (hfacet : ∀ k : ℤ, target d k = -∑ r ∈ Finset.Ico 1 (m d), c r * integerFacetFraction (m d) r k)
    (hactive : ((Finset.Ico 1 (m d)).filter (fun r ↦ 0 < c r)).lcm
      (fun r ↦ m d / (m d).gcd r) = m d) :
    ∃ (K : Set (HostAxis (d-1) → ℝ)) (E : ℤ → ℚ[X]) (N : ℕ),
      IsRationalPolytope K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ 0 < N ∧
      (fun x : HostAxis (d-1) → ℝ ↦ -x) '' K = K ∧
      EhrhartPresentation K (m 0) E ∧
      (∀ j ≤ d, ∀ k : ℤ, (E k).coeff j - (E 0).coeff j = (N:ℚ) * target j k) ∧
      ∀ i ≤ d+1, ∀ k : ℕ, 0 < k → (AllFacesMeetLattice K i k ↔ m i ∣ k) := by
  obtain ⟨P,E,N,hP,hcv,hi,hN,hsym,⟨hPer,hCount⟩,hCoeff,hIndex⟩ :=
    integer_convex_prescription_mode true d hd m hm htop chain target hperiod hzero hhigh c hc hfacet hactive
  obtain ⟨w,hw⟩ := hsym rfl
  let K := shift (-w) '' P
  refine ⟨K,E,N,(idChart _).place_rational (-w) hP,
    hcv.affine_image (shift (-w)).toAffineMap,shift_has_interior (-w) hi,hN,
    translate_to_origin w P hw,⟨hPer,?_⟩,hCoeff,?_⟩
  · intro k hk
    have eq := (idChart _).place_count (-w) P hk
    change (dilatedLattice k K).ncard = _ at eq
    rw [eq]
    exact hCount k hk
  · intro i hi k hk
    exact (shift_index_iff P (-w) i k).trans (hIndex i hi k hk)

#print axioms symmetric_prescription_exact_indices
end
end KiwiLean.R001
