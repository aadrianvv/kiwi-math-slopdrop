import KiwiLean.Wave3_7Cone
import KiwiLean.Wave3_7Orientation

/-!
Prepare the local graft in coordinates of a smooth lattice corner.
The lattice orientation is chosen from the opening direction. The positive
integer truncation lies beyond the placed cap and beyond every nonbase
constraint on the retained part of the orthant.
-/
namespace KiwiLean.Wave3_7
open Finset Set

section Orthant
variable {J : Type*}

/-- The inward cone in coordinates of a smooth lattice corner. -/
def closedOrthant (J : Type*) : Set (J → ℝ) := {x | ∀ j, 0 ≤ x j}

private def orthantRay [DecidableEq J] (j : J) : J → ℤ := Pi.single j 1

private theorem cast_orthantRay [DecidableEq J] (j : J) :
    castPoint (orthantRay j) = Pi.single j 1 := by
  ext i
  simp [castPoint,orthantRay,Pi.single_apply,apply_ite Int.cast]

private theorem closedOrthant_eq_cone [Fintype J] [DecidableEq J] :
    closedOrthant J = latticeRayCone 0 (orthantRay (J := J)) := by
  ext x
  have he (t : J → ℝ) (i : J) : (∑ j, t j • castPoint (orthantRay j)) i = t i := by
    simp [Finset.sum_apply,cast_orthantRay,Pi.single_apply,mul_ite]
  constructor
  · intro hx
    refine ⟨x,hx,?_⟩
    ext i
    simp [he,castPoint]
  · rintro ⟨t,ht,heq⟩
    intro i
    simpa [heq,he,castPoint] using ht i

private theorem uniform_nat {I : Type*} [Fintype I] (v : I → ℝ) (T : ℝ) :
    ∃ B : ℕ, 0 < B ∧ T < (B : ℝ) ∧ ∀ i, v i < (B : ℝ) := by
  have hv (i : I) := exists_nat_gt (v i)
  choose N hN using hv
  obtain ⟨M,hM⟩ := exists_nat_gt (max T 0)
  let B := M+∑ i, N i
  have hb (i : I) : N i ≤ B := (single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_left _ _)
  have hMb : (M : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr (Nat.le_add_right _ _)
  refine ⟨B,?_,((le_max_left T 0).trans_lt hM).trans_le hMb,
    fun i => (hN i).trans_le (Nat.cast_le.mpr (hb i))⟩
  exact_mod_cast ((le_max_right T 0).trans_lt hM).trans_le hMb

private theorem closedOrthant_strict_upper [Fintype J] [DecidableEq J] {I : Type*} [Fintype I]
    (h : (J → ℝ) →ₗ[ℝ] ℝ) (f : I → (J → ℝ) →ₗ[ℝ] ℝ)
    (hf : ∀ i j, f i (Pi.single j 1) < 0) :
    ∃ C : ℕ, 0 < C ∧ ∀ x ∈ closedOrthant J, ∀ i, h x + (C : ℝ)*f i x ≤ 0 := by
  obtain ⟨C,hC,-,hCd⟩ := uniform_nat
    (fun p : I × J => h (Pi.single p.2 1) / (-(f p.1 (Pi.single p.2 1)))) 0
  refine ⟨C,hC,?_⟩
  intro x hx i
  have hr (j : J) : h (castPoint (orthantRay j)) + (C : ℝ)*f i (castPoint (orthantRay j)) ≤ 0 := by
    rw [cast_orthantRay]
    have hb := (div_lt_iff₀ (neg_pos.mpr (hf i j))).mp (hCd (i,j))
    change h (Pi.single j 1) < (C : ℝ)*(-(f i (Pi.single j 1))) at hb
    linarith only [hb]
  rw [closedOrthant_eq_cone] at hx
  obtain ⟨r,hr₀,rfl⟩ := hx
  have hzero : (castPoint (0 : J → ℤ)) = 0 := by ext j; simp [castPoint]
  rw [hzero,zero_add]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_nonpos
  intro j _
  have hb := mul_nonpos_of_nonneg_of_nonpos (hr₀ j) (hr j)
  linear_combination hb

end Orthant

section Placement
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Intersection of the cap's nonbase half-spaces. -/
def nonbaseRegion (f : I → (J → ℝ) →ₗ[ℝ] ℝ) (b : I → ℝ) : Set (J → ℝ) :=
  {x | ∀ i, f i x ≤ b i}

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem nonbaseRegion_convex (f : I → (J → ℝ) →ₗ[ℝ] ℝ) (b : I → ℝ) :
    Convex ℝ (nonbaseRegion f b) := by
  have he : nonbaseRegion f b = ⋂ i, {x | f i x ≤ b i} := by
    ext x
    simp [nonbaseRegion]
  rw [he]
  exact convex_iInter fun i => convex_halfSpace_le (f i).isLinear (b i)

/-- All geometric data of one local graft, after the cap is placed. -/
structure PreparedOrthantGraft (Q : Set (J → ℝ)) where
  height : (J → ℝ) →ₗ[ℝ] ℝ
  heightPositive : ∀ [DecidableEq J] (j : J), 0 < height (Pi.single j 1)
  baseHeight : ℝ
  cutHeight : ℕ
  freeRegion : Set (J → ℝ)
  separated : baseHeight < (cutHeight : ℝ)
  freeConvex : Convex ℝ freeRegion
  capInCorner : graftCap height freeRegion baseHeight ⊆
    graftCorner height (closedOrthant J) cutHeight
  retainedInFree : graftHost height (closedOrthant J) cutHeight ⊆ freeRegion
  capRational : IsRationalPolytope (graftCap height freeRegion baseHeight)
  baseIntegral : IsIntegralPolytope (graftBase height freeRegion baseHeight)
  cornerIntegral : IsIntegralPolytope (graftCorner height (closedOrthant J) cutHeight)
  sectionIntegral : IsIntegralPolytope (graftSection height (closedOrthant J) cutHeight)
  capNonempty : (graftCap height freeRegion baseHeight).Nonempty
  placement : ∃ (L : LatticeLinearEquiv J) (t : J → ℤ),
    L.place t '' Q = graftCap height freeRegion baseHeight
  count : ∀ k : ℕ, 0 < k → (dilatedLattice k (graftCap height freeRegion baseHeight)).ncard =
    (dilatedLattice k Q).ncard

/-- Fit a strict cap into a lattice orthant, choosing an integral cut
section past the cap and past all supporting constraints on the upper part. -/
theorem prepare_orthant_graft_with_chart
    (normal : (J → ℝ) →ₗ[ℝ] ℝ) (f : I → (J → ℝ) →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hZ : ∀ z : J → ℤ, ∃ d : ℤ, normal (castPoint z) = (d : ℝ))
    (u : J → ℤ) (j : J) (hunit : u j = 1)
    (hopen : ∀ i, f i (castPoint u) < 0) (hnopen : 0 < normal (castPoint u))
    (hQ : IsRationalPolytope (graftCap normal (nonbaseRegion f b) 0))
    (hF : IsIntegralPolytope (graftBase normal (nonbaseRegion f b) 0))
    (hnQ : (graftCap normal (nonbaseRegion f b) 0).Nonempty) :
    ∃ (D : PreparedOrthantGraft (graftCap normal (nonbaseRegion f b) 0))
      (L : LatticeLinearEquiv J) (t : J → ℤ),
      L.place t '' graftCap normal (nonbaseRegion f b) 0 =
        graftCap D.height D.freeRegion D.baseHeight ∧
      ∀ x, D.height (L.place t x) = D.baseHeight + normal x := by
  classical
  let Q := graftCap normal (nonbaseRegion f b) 0
  let F := graftBase normal (nonbaseRegion f b) 0
  let normals : Option I → (J → ℝ) →ₗ[ℝ] ℝ := fun i => i.elim (-normal) f
  have ho (i : Option I) : normals i (castPoint u) < 0 := by
    cases i with
    | none => exact neg_neg_of_pos hnopen
    | some i => exact hopen i
  obtain ⟨L,hL⟩ := exists_strict_lattice_orientation normals u j hunit ho
  obtain ⟨t,ht⟩ := L.exists_place_nonnegative hQ
  let g (i : I) := (f i).comp L.real.toLinearMap
  let h := normal.comp L.real.toLinearMap
  let a := h (castPoint t)
  let b' (i : I) := b i + g i (castPoint t)
  let R := nonbaseRegion g b'
  have hf (i : I) (j : J) : g i (Pi.single j 1) < 0 := hL (.some i) j
  have hpos (j : J) : 0 < h (Pi.single j 1) := by
    have hh := hL none j
    change -(normal (L.real (Pi.single j 1))) < 0 at hh
    exact neg_neg_iff_pos.mp hh
  have eqQ : L.place t '' Q = graftCap h R a := by
    ext x
    have hm : x ∈ L.place t '' Q ↔ (L.place t).symm x ∈ Q := by
      constructor
      · rintro ⟨q,hq,hqx⟩
        rw [← hqx,AffineEquiv.symm_apply_apply]
        exact hq
      · intro hx
        exact ⟨_,hx,(L.place t).apply_symm_apply x⟩
    rw [hm,L.place_symm_apply]
    change ((∀ i, g i (x - castPoint t) ≤ b i) ∧ h (x - castPoint t) ≤ 0) ↔
      (∀ i, g i x ≤ b' i) ∧ h x ≤ a
    simp only [map_sub]
    exact ⟨fun hx => ⟨fun i => (sub_le_iff_le_add.mp (hx.1 i)),by linarith [hx.2]⟩,
      fun hx => ⟨fun i => (sub_le_iff_le_add.mpr (hx.1 i)),by linarith [hx.2]⟩⟩
  have eqF : L.place t '' F = graftBase h R a := by
    ext x
    have hm : x ∈ L.place t '' F ↔ (L.place t).symm x ∈ F := by
      constructor
      · rintro ⟨q,hq,hqx⟩
        rw [← hqx,AffineEquiv.symm_apply_apply]
        exact hq
      · intro hx
        exact ⟨_,hx,(L.place t).apply_symm_apply x⟩
    rw [hm,L.place_symm_apply]
    change ((∀ i, g i (x - castPoint t) ≤ b i) ∧ h (x - castPoint t) = 0) ↔
      (∀ i, g i x ≤ b' i) ∧ h x = a
    simp only [map_sub,sub_eq_zero]
    exact ⟨fun hx => ⟨fun i => (sub_le_iff_le_add.mp (hx.1 i)),hx.2⟩,
      fun hx => ⟨fun i => (sub_le_iff_le_add.mpr (hx.1 i)),hx.2⟩⟩
  have hInt (j : J) : ∃ d : ℕ, 0 < d ∧ h (castPoint (orthantRay j)) = (d : ℝ) := by
    obtain ⟨z,hz⟩ := hZ (L.integer (orthantRay j))
    have he : h (castPoint (orthantRay j)) = (z : ℝ) := by
      change normal (L.real (castPoint (orthantRay j))) = _
      rw [L.int_cast,hz]
    have hzpos : 0 < z := by
      have hh := hpos j
      rw [← cast_orthantRay,he] at hh
      exact_mod_cast hh
    refine ⟨z.toNat,by omega,?_⟩
    rw [he,← Int.cast_natCast,Int.toNat_of_nonneg hzpos.le]
  choose d hd hd' using hInt
  obtain ⟨C,hCp,hC⟩ := closedOrthant_strict_upper h g hf
  obtain ⟨T,-,hTa,hTb⟩ := uniform_nat (fun i => -(C : ℝ)*b' i) a
  obtain ⟨H,hH,-,hcorner,hsection⟩ := exists_integral_cone_truncation
    (0 : J → ℤ) orthantRay h d hd hd' T
  have h0 : h (castPoint (0 : J → ℤ)) = 0 := by
    have e : (castPoint (0 : J → ℤ)) = 0 := by ext j; simp [castPoint]
    rw [e,map_zero]
  rw [h0,zero_add,← closedOrthant_eq_cone] at hcorner hsection
  have hab : a < (H : ℝ) := hTa.trans hH
  refine ⟨{
    height := h
    heightPositive := by
      intro inst i
      convert hpos i using 2
      congr 1
      exact Subsingleton.elim _ _
    baseHeight := a
    cutHeight := H
    freeRegion := R
    separated := hab
    freeConvex := nonbaseRegion_convex _ _
    capInCorner := ?_
    retainedInFree := ?_
    capRational := eqQ ▸ L.place_rational t hQ
    baseIntegral := eqF ▸ L.place_integral t hF
    cornerIntegral := hcorner
    sectionIntegral := hsection
    capNonempty := eqQ ▸ hnQ.image _
    placement := ⟨L,t,eqQ⟩
    count := ?_ }, L, t, eqQ, ?_⟩
  · intro x hx
    exact ⟨ht (eqQ ▸ hx),hx.2.trans hab.le⟩
  · intro x hx i
    have he := hC x hx.1 i
    have hb : -(C : ℝ) * b' i < h x := (hTb i).trans (hH.trans_le hx.2)
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hCp)
    linarith only [he,hb]
  · intro k hk
    rw [← eqQ]
    exact L.place_count t Q hk

  · intro x
    change h (L.place t x) = a + normal x
    rw [L.place_apply,map_add]
    change a + normal (L.real (L.real.symm x)) = _
    rw [LinearEquiv.apply_symm_apply]

/-- Count-only projection of the chart-bearing construction. -/
theorem prepare_orthant_graft
    (normal : (J → ℝ) →ₗ[ℝ] ℝ) (f : I → (J → ℝ) →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hZ : ∀ z : J → ℤ, ∃ d : ℤ, normal (castPoint z) = (d : ℝ))
    (u : J → ℤ) (j : J) (hunit : u j = 1)
    (hopen : ∀ i, f i (castPoint u) < 0) (hnopen : 0 < normal (castPoint u))
    (hQ : IsRationalPolytope (graftCap normal (nonbaseRegion f b) 0))
    (hF : IsIntegralPolytope (graftBase normal (nonbaseRegion f b) 0))
    (hnQ : (graftCap normal (nonbaseRegion f b) 0).Nonempty) :
    Nonempty (PreparedOrthantGraft (graftCap normal (nonbaseRegion f b) 0)) := by
  obtain ⟨D, -, -, -, -⟩ := prepare_orthant_graft_with_chart normal f b hZ u j hunit
    hopen hnopen hQ hF hnQ
  exact ⟨D⟩

end Placement

section ApplyGraft
variable {J : Type*} [Fintype J] {Q P P₀ : Set (J → ℝ)}

/-- Once the current host agrees with the chosen smooth orthant below the
cut, a prepared cap gives a rational convex replacement at that corner.
Its exact count differs from the original host's count plus the original
cap's count by a proven polynomial. -/
theorem PreparedOrthantGraft.apply_to_host (D : PreparedOrthantGraft Q)
    (hP : IsRationalPolytope P) (hPc : Convex ℝ P) (hP₀ : IsIntegralPolytope P₀)
    (hsub : P ⊆ P₀) (horthant : P ⊆ closedOrthant J)
    (hloc : graftCorner D.height P D.cutHeight =
      graftCorner D.height (closedOrthant J) D.cutHeight)
    (hn : (graftHost D.height P D.cutHeight).Nonempty) :
    ∃ K : Set (J → ℝ), K ⊆ P ∧ IsRationalPolytope K ∧ Convex ℝ K ∧
      K ∩ {x | (D.cutHeight : ℝ) ≤ D.height x} = graftHost D.height P D.cutHeight ∧
      ∃ B : Polynomial ℚ, ∀ k : ℕ, 0 < k →
        ((dilatedLattice k K).ncard : ℚ) = (dilatedLattice k P).ncard +
          (dilatedLattice k Q).ncard + B.eval (k : ℚ) := by
  have hcap : graftCap D.height D.freeRegion D.baseHeight ⊆ P := by
    intro x hx
    have hl := D.capInCorner hx
    rw [← hloc] at hl
    exact hl.1
  have hhost : graftHost D.height P D.cutHeight ⊆ D.freeRegion :=
    (Set.inter_subset_inter_left _ horthant).trans D.retainedInFree
  have hsection : graftSection D.height P D.cutHeight =
      graftSection D.height (closedOrthant J) D.cutHeight := by
    have he (P : Set (J → ℝ)) :
        graftSection D.height P D.cutHeight =
          graftCorner D.height P D.cutHeight ∩ {x | D.height x = (D.cutHeight : ℝ)} := by
      ext x
      exact ⟨fun ⟨hx,he⟩ => ⟨⟨hx,he.le⟩,he⟩,fun ⟨⟨hx,_⟩,he⟩ => ⟨hx,he⟩⟩
    rw [he,he,hloc]
  have hS : IsIntegralPolytope (graftSection D.height P D.cutHeight) := hsection ▸ D.sectionIntegral
  let K := graft D.height P D.freeRegion D.baseHeight D.cutHeight
  refine ⟨K,graft_subset_host hPc hcap,graft_rational _ _ _ hP D.capRational hS,graft_convex,
    graft_upper hPc hcap,?_⟩
  obtain ⟨B,hB⟩ := graft_polynomial_correction hPc D.freeConvex hcap hhost D.capNonempty hn
    D.separated hP₀ hsub (hloc ▸ D.cornerIntegral) D.baseIntegral hS
  refine ⟨B,fun k hk => ?_⟩
  rw [hB k hk,D.count k hk]

/-- The closed neighborhood used by one prepared graft fits inside a
fixed nonnegative coordinate box. -/
theorem PreparedOrthantGraft.neighborhood_subset_box (D : PreparedOrthantGraft Q) :
    ∃ B : ℕ, graftCorner D.height (closedOrthant J) D.cutHeight ⊆
      {x | ∀ j, 0 ≤ x j ∧ x j ≤ (B : ℝ)} := by
  classical
  obtain ⟨B,-,-,hB⟩ := uniform_nat
    (fun j : J => (D.cutHeight : ℝ) / D.height (Pi.single j 1)) 0
  refine ⟨B,?_⟩
  intro x hx j
  have hc := hx.1
  rw [closedOrthant_eq_cone] at hc
  obtain ⟨r,hr,heq⟩ := hc
  have he (j : J) : x j = r j := by
    rw [heq]
    simp [Finset.sum_apply,castPoint,orthantRay,Pi.single_apply,mul_ite]
  have hsum : D.height x = ∑ i, r i * D.height (Pi.single i 1) := by
    have hz : (castPoint (0 : J → ℤ)) = 0 := by ext i; simp [castPoint]
    rw [heq,hz,zero_add,map_sum]
    simp only [map_smul,smul_eq_mul,cast_orthantRay]
  have hrle : r j * D.height (Pi.single j 1) ≤ (D.cutHeight : ℝ) := by
    calc
      _ ≤ ∑ i, r i * D.height (Pi.single i 1) :=
        single_le_sum (fun i _ => mul_nonneg (hr i) (D.heightPositive i).le) (mem_univ j)
      _ = D.height x := hsum.symm
      _ ≤ _ := hx.2
  exact ⟨hx.1 j,by rw [he]; exact ((le_div_iff₀ (D.heightPositive j)).mpr hrle).trans (hB j).le⟩

#print axioms PreparedOrthantGraft.neighborhood_subset_box
#print axioms prepare_orthant_graft
#print axioms PreparedOrthantGraft.apply_to_host

end ApplyGraft
end KiwiLean.Wave3_7
