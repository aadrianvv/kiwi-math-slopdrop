import KiwiLean.R001.PrimitiveFacetList
import KiwiLean.R001.ExactIndices
import KiwiLean.R001.SignedLatticeExpansion

/-! A bounded polytope can use an exterior integral apex not on any
supporting plane. The support fractional parts are unchanged. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set Finset
noncomputable section

/-- A finite family of surjective integer rows admits a common integral
direction on which none of them vanish. -/
theorem avoid_integral_rows {I M : Type*} [AddCommGroup M] [Module ℤ M]
    (S : Finset I) (f : I → M →ₗ[ℤ] ℤ) (hf : ∀ i ∈ S, Function.Surjective (f i)) :
    ∃ z, ∀ i ∈ S, f i z ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨z,hz⟩ := ih (fun j hj ↦ hf j (mem_insert_of_mem hj))
    by_cases h : f i z = 0
    · obtain ⟨u,hu⟩ := hf i (mem_insert_self _ _) 1
      let N : ℕ := 1 + ∑ j ∈ S, (f j z).natAbs
      have hN : 0 < N := by dsimp [N]; omega
      refine ⟨z+N • u,?_⟩
      intro j hj
      rw [(f j).map_add,map_nsmul,nsmul_eq_mul]
      rcases mem_insert.mp hj with rfl | hj
      · simp [h,hu,hN.ne']
      · by_cases hv : f j u = 0
        · simpa [hv] using hz j hj
        · intro H
          have hA : (f j z).natAbs = N * (f j u).natAbs := by
            have hh : f j z = -((N:ℤ)*f j u) := by linarith
            have hh' := congrArg Int.natAbs hh
            simpa only [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] using hh'
          have hB : N ≤ (f j z).natAbs := by
            rw [hA]
            exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hv)
          have hC : (f j z).natAbs ≤ ∑ j ∈ S, (f j z).natAbs :=
            single_le_sum (f := fun j ↦ (f j z).natAbs) (fun j _ ↦ Nat.zero_le _) hj
          dsimp [N] at hB
          omega
    · refine ⟨z,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact h
      · exact hz j hj

/-- Choose an exterior integral point never on a given facet plane. After
translation all heights are nonzero and at least one is negative. -/
theorem exterior_integral_apex {I M : Type*} [Fintype I] [Nonempty I]
    [AddCommGroup M] [Module ℤ M]
    (f : I → M →ₗ[ℤ] ℤ) (b : I → ℚ) (hf : ∀ i, Function.Surjective (f i)) :
    ∃ z, (∀ i, b i - (f i z:ℚ) ≠ 0) ∧ ∃ i, b i - (f i z:ℚ) < 0 := by
  classical
  obtain ⟨u₀,hu₀⟩ := avoid_integral_rows univ f (fun i _ ↦ hf i)
  let i₀ : I := Classical.choice inferInstance
  let u := if 0 < f i₀ u₀ then u₀ else -u₀
  have hu (i : I) : f i u ≠ 0 := by
    unfold u
    split_ifs
    · exact hu₀ i (mem_univ i)
    · simpa using hu₀ i (mem_univ i)
  have huPos : 0 < f i₀ u := by
    unfold u
    split_ifs with h
    · exact h
    · rw [map_neg,neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt h) (hu₀ i₀ (mem_univ i₀))
  have hB (i : I) : ∃ n : ℕ, |b i| < (n:ℚ) := exists_nat_gt _
  choose N hN using hB
  let B : ℕ := ∑ i, N i
  have hB' (i : I) : |b i| < (B:ℚ) :=
    (hN i).trans_le (Nat.cast_le.mpr (single_le_sum (fun j _ ↦ Nat.zero_le _) (mem_univ i)))
  refine ⟨B • u,?_,i₀,?_⟩
  · intro i he
    have H := sub_eq_zero.mp he
    rw [map_nsmul,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast] at H
    have ha : (1:ℚ) ≤ |(f i u:ℚ)| := by
      have hz : (1:ℤ) ≤ |f i u| := by
        have h := abs_pos.mpr (hu i)
        omega
      exact_mod_cast hz
    have hb : (B:ℚ) ≤ |b i| := by
      rw [H,abs_mul,abs_of_nonneg (Nat.cast_nonneg B)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg B)
    exact (hB' i).not_ge hb
  · apply sub_neg.mpr
    rw [map_nsmul,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
    have h₁ : (1:ℚ) ≤ (f i₀ u:ℚ) := by
      have h : (1:ℤ) ≤ f i₀ u := by omega
      exact_mod_cast h
    have h₂ : (B:ℚ) ≤ (B:ℚ)*(f i₀ u:ℚ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg B)
    exact ((le_abs_self _).trans_lt (hB' i₀)).trans_le h₂

/-- An integral shift of a support height does not change its fractional
contribution at any integer dilation. -/
theorem fractional_height_shift (b : ℚ) (z k : ℤ) :
    Int.fract ((b-(z:ℚ))*k) = Int.fract (b*k) := by
  rw [sub_mul,sub_eq_add_neg,← Int.cast_mul,← Int.cast_neg,Int.fract_add_intCast]

/-- The identity lattice chart lets us reuse the checked integral-affine
transport results for pure translations. -/
def identityLatticeChart (J : Type*) : LatticeLinearEquiv J where
  integer := LinearEquiv.refl ℤ _
  rational := LinearEquiv.refl ℚ _
  real := LinearEquiv.refl ℝ _
  int_cast := fun _ ↦ rfl
  rat_cast := fun _ ↦ rfl

@[simp] theorem identity_place {J : Type*} (z : J → ℤ) (x : J → ℝ) :
    (identityLatticeChart J).place z x = castPoint z + x := by
  rw [LatticeLinearEquiv.place_apply]
  rfl

theorem integral_shift_involutive {J : Type*} (z : J → ℤ) (P : Set (J → ℝ)) :
    (identityLatticeChart J).place (-z) '' ((identityLatticeChart J).place z '' P) = P := by
  rw [image_image]
  have h : (⇑((identityLatticeChart J).place (-z))) ∘ (⇑((identityLatticeChart J).place z)) = id := by
    funext x
    simp only [Function.comp_apply,identity_place,id_eq]
    have hn : castPoint (-z) = -castPoint z := by ext j; simp [castPoint]
    rw [hn,neg_add_cancel_left]
  change (((identityLatticeChart J).place (-z)) ∘ ((identityLatticeChart J).place z)) '' P = P
  rw [h,image_id]

theorem integral_shift_admissible {J : Type*} [Fintype J] (z : J → ℤ)
    (P : Set (J → ℝ)) (i k : ℕ) (h : AllFacesMeetLattice P i k) :
    AllFacesMeetLattice ((identityLatticeChart J).place z '' P) i k := by
  intro F hF hn hdim
  let L := identityLatticeChart J
  let G := L.place (-z) '' F
  have he : L.place z '' G = F := by
    simpa only [neg_neg] using integral_shift_involutive (-z) F
  have hG := placed_exposed L (-z) hF
  rw [integral_shift_involutive] at hG
  have hGn : G.Nonempty := hn.image _
  have hGdim := (placed_face_finrank L (-z) F).trans hdim
  have hW := h G hG hGn hGdim
  rw [← he]
  exact (placed_span_index_iff L z G k).mpr hW

theorem integral_shift_admissible_iff {J : Type*} [Fintype J] (z : J → ℤ)
    (P : Set (J → ℝ)) (i k : ℕ) :
    AllFacesMeetLattice ((identityLatticeChart J).place z '' P) i k ↔
      AllFacesMeetLattice P i k := by
  constructor
  · intro h
    have H := integral_shift_admissible (-z) ((identityLatticeChart J).place z '' P) i k h
    rwa [integral_shift_involutive] at H
  · exact integral_shift_admissible z P i k

theorem primitive_facet_shift {J : Type*} [Fintype J] {P : Set (J → ℝ)}
    (L : PrimitiveFacetList P) (z : J → ℤ) :
    let a := fun i ↦ realHeight (L.row i)
    let b := fun i ↦ (L.height i-(L.row i z:ℚ):ℚ)
    (identityLatticeChart J).place (-z) '' P = inequalityBody a (fun i ↦ (b i:ℝ)) ∧
    ∀ i, (identityLatticeChart J).place (-z) '' L.facet i =
      supportFace a (fun i ↦ (b i:ℝ)) i := by
  dsimp only
  let a := fun i ↦ realHeight (L.row i)
  let Y := inequalityBody a (fun i ↦ ((L.height i - (L.row i z:ℚ):ℚ):ℝ))
  have hz : castPoint (-z) = -castPoint z := by ext j; simp [castPoint]
  have H (i : Fin L.size) : a i (castPoint z) = (L.row i z:ℝ) :=
    realHeight_cast_int _ (L.surjective_row i) z
  have hc : (identityLatticeChart J).place (-z) '' P = Y := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩ i
      change a i ((identityLatticeChart J).place (-z) y) ≤ ((L.height i-(L.row i z:ℚ):ℚ):ℝ)
      rw [identity_place,hz,map_add,map_neg,H,Rat.cast_sub,Rat.cast_intCast]
      have h := (L.membership ▸ hy) i
      linarith
    · intro hx
      refine ⟨castPoint z+x,?_ ,?_⟩
      · have hP : (castPoint z+x) ∈ inequalityBody a (fun i ↦ (L.height i:ℝ)) := by
          intro i
          change a i (castPoint z+x) ≤ _
          rw [map_add,H]
          have h := hx i
          change a i x ≤ ((L.height i - (L.row i z:ℚ):ℚ):ℝ) at h
          rw [Rat.cast_sub,Rat.cast_intCast] at h
          linarith
        exact L.membership.symm ▸ hP
      · rw [identity_place,hz,neg_add_cancel_left]
  refine ⟨hc,?_⟩
  intro i
  ext x
  constructor
  · rintro ⟨y,⟨hy,hyi⟩,rfl⟩
    have hmem : (identityLatticeChart J).place (-z) y ∈ (identityLatticeChart J).place (-z) '' P :=
      ⟨y,hy,rfl⟩
    rw [hc] at hmem
    refine ⟨hmem,?_⟩
    change a i ((identityLatticeChart J).place (-z) y) = ((L.height i-(L.row i z:ℚ):ℚ):ℝ)
    rw [identity_place,hz,map_add,map_neg,H,Rat.cast_sub,Rat.cast_intCast]
    change a i y = (L.height i:ℝ) at hyi
    linarith
  · rintro ⟨hx,he⟩
    have H' : x ∈ (identityLatticeChart J).place (-z) '' P := hc.symm ▸ hx
    obtain ⟨y,hy,rfl⟩ := H'
    refine ⟨y,⟨hy,?_⟩,rfl⟩
    change a i ((identityLatticeChart J).place (-z) y) = ((L.height i-(L.row i z:ℚ):ℚ):ℝ) at he
    rw [identity_place,hz,map_add,map_neg,H,Rat.cast_sub,Rat.cast_intCast] at he
    exact (by linarith : a i y = (L.height i:ℝ))

/-- The shifted inequalities continue to be the exact, distinct facets. -/
def PrimitiveFacetList.shift {J : Type*} [Fintype J] {P : Set (J → ℝ)}
    (L : PrimitiveFacetList P) (z : J → ℤ) :
    PrimitiveFacetList ((identityLatticeChart J).place (-z) '' P) := by
  let T := (identityLatticeChart J).place (-z)
  let a := fun i ↦ realHeight (L.row i)
  let b := fun i ↦ L.height i-(L.row i z:ℚ)
  obtain ⟨hb,hf⟩ := primitive_facet_shift L z
  have ht (i : Fin L.size) : T '' L.facet i =
      {y | y ∈ T '' P ∧ a i y = (b i:ℝ)} := by
    change T '' P = inequalityBody a (fun i ↦ (b i:ℝ)) at hb
    have hfi := hf i
    change T '' L.facet i = supportFace a (fun i ↦ (b i:ℝ)) i at hfi
    rw [hb,hfi]
    rfl
  refine ⟨L.size,L.row,b,L.surjective_row,hb,?_,?_⟩
  · intro i
    obtain ⟨x,hx,hxi,hsp⟩ := L.span_face i
    have H : T x ∈ T '' L.facet i := ⟨x,⟨hx,hxi⟩,rfl⟩
    rw [ht i] at H
    refine ⟨T x,H.1,H.2,?_⟩
    rw [← ht i]
    change affineSpan ℝ (T.toAffineMap '' L.facet i) = _
    rw [← AffineSubspace.map_span]
    change affineSpan ℝ (L.facet i) = _ at hsp
    rw [hsp,AffineSubspace.map_mk']
    congr 1
    change (a i).ker.map LinearMap.id = _
    rw [Submodule.map_id]
  · intro i j hij he
    have H := (ht i).trans (he.trans (ht j).symm)
    exact L.different_faces i j hij ((Set.image_injective.mpr T.injective) H)

theorem PrimitiveFacetList.size_pos {J : Type*} [Fintype J] [Nonempty J] {P : Set (J → ℝ)}
    (L : PrimitiveFacetList P) (hP : IsRationalPolytope P) : 0 < L.size := by
  classical
  by_contra! h
  have hn : L.size = 0 := by omega
  let j : J := Classical.choice inferInstance
  let x : J → ℝ := Pi.single j 1
  have hx : x ≠ 0 := by
    intro he
    have H := congrFun he j
    simp [x] at H
  have hp := hP
  rw [L.membership] at hp
  obtain ⟨B,hB⟩ := rational_hull_ray_radius _ _ hp x hx
  let t := max B 0 + 1
  have h := hB (a:=t) (show t ∈ feasibleRadius (fun i ↦ realHeight (L.row i) x)
    (fun i ↦ (L.height i:ℝ)) from ⟨by dsimp [t]; positivity,
      fun i ↦ False.elim (by have := i.isLt; omega)⟩)
  have he : B ≤ max B 0 := le_max_left _ _
  dsimp [t] at h
  linarith

theorem PrimitiveFacetList.exterior_shift {J : Type*} [Fintype J] [Nonempty J]
    {P : Set (J → ℝ)} (L : PrimitiveFacetList P) (hP : IsRationalPolytope P) :
    ∃ z : J → ℤ, (∀ i, (L.shift z).height i ≠ 0) ∧ ∃ i, (L.shift z).height i < 0 := by
  have : Nonempty (Fin L.size) := ⟨⟨0,L.size_pos hP⟩⟩
  obtain ⟨z,hz,hneg⟩ := exterior_integral_apex L.row L.height L.surjective_row
  exact ⟨z,hz,hneg⟩

/-- A nonempty full-dimensional rational body in positive ambient
dimension can be presented with primitive facets and an exterior lattice
origin, retaining every admissible multiplier and all lattice counts. -/
theorem exterior_represented_polytope {J : Type*} [Fintype J] [Nonempty J]
    {P : Set (J → ℝ)} (hP : IsRationalPolytope P) (hI : (interior P).Nonempty) :
    ∃ (Q : Set (J → ℝ)) (L : PrimitiveFacetList Q),
      IsRationalPolytope Q ∧ Q.Nonempty ∧
      (∀ i, L.height i ≠ 0) ∧ (∃ i, L.height i < 0) ∧
      (∀ k : ℕ, 0 < k → (dilatedLattice k Q).ncard = (dilatedLattice k P).ncard) ∧
      (∀ i k, AllFacesMeetLattice Q i k ↔ AllFacesMeetLattice P i k) := by
  obtain ⟨L⟩ := primitive_facet_list_exists hP hI
  obtain ⟨z,hz,hN⟩ := L.exterior_shift hP
  let Q := (identityLatticeChart J).place (-z) '' P
  refine ⟨Q,L.shift z,(identityLatticeChart J).place_rational (-z) hP,
    (hI.mono interior_subset).image _,hz,hN,?_,?_⟩
  · intro k hk
    exact (identityLatticeChart J).place_count (-z) P hk
  · intro i k
    exact integral_shift_admissible_iff (-z) P i k

@[simp] theorem realHeight_neg {J : Type*} [Fintype J] (f : (J → ℤ) →ₗ[ℤ] ℤ) :
    realHeight (-f) = -realHeight f := by
  classical
  apply LinearMap.ext
  intro x
  simp [realHeight,LinearMap.sum_apply,smul_eq_mul,neg_mul]

/-- Every nonzero support plane can be read at a positive height by
reversing the primitive row if necessary. -/
theorem PrimitiveFacetList.positive_height_on {J : Type*} [Fintype J]
    {P F : Set (J → ℝ)} (L : PrimitiveFacetList P) (i : Fin L.size)
    (hi : L.height i ≠ 0) (hF : F ⊆ L.facet i) :
    ∃ (f : (J → ℤ) →ₗ[ℤ] ℤ), Function.Surjective f ∧ 0 < |L.height i| ∧
      ∀ x ∈ F, realHeight f x = (|L.height i|:ℚ) := by
  by_cases h : 0 < L.height i
  · rw [abs_of_pos h]
    exact ⟨L.row i,L.surjective_row i,h,fun x hx ↦ (hF hx).2⟩
  · have hn := lt_of_le_of_ne (le_of_not_gt h) hi
    rw [abs_of_neg hn]
    refine ⟨-L.row i,?_,neg_pos.mpr hn,?_⟩
    · intro y
      obtain ⟨x,hx⟩ := L.surjective_row i (-y)
      exact ⟨x,by simp [hx]⟩
    · intro x hx
      rw [realHeight_neg,LinearMap.neg_apply,Rat.cast_neg,(hF hx).2]

#print axioms PrimitiveFacetList.positive_height_on
#print axioms exterior_represented_polytope
#print axioms PrimitiveFacetList.exterior_shift
#print axioms PrimitiveFacetList.shift
#print axioms primitive_facet_shift
#print axioms integral_shift_admissible
#print axioms exterior_integral_apex
#print axioms fractional_height_shift
end
end KiwiLean.R001
