import KiwiLean.R001.PlaneCount
import KiwiLean.R001.PyramidProfiles

/-! A rational hull of smaller affine dimension lies in a primitive
integral height plane with rational height. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set Finset
noncomputable section

private theorem pi_decompose {J R : Type*} [Fintype J] [DecidableEq J] [Semiring R] (x : J → R) :
    (∑ j : J, x j • (Pi.single j (1:R))) = x := by
  classical
  ext j
  simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]

/-- Recover a rational direction using only rational linear algebra. The
real affine-span assumption forces the rational difference span to be proper. -/
theorem primitive_plane_exists {J : Type*} [Fintype J] {P : Set (J → ℝ)}
    (hP : IsRationalPolytope P) (hN : P.Nonempty)
    (hA : affineSpan ℝ P ≠ ⊤) :
    ∃ (f : (J → ℤ) →ₗ[ℤ] ℤ) (b : ℚ),
      Function.Surjective f ∧ ∀ x ∈ P, realHeight f x = (b:ℝ) := by
  classical
  obtain ⟨V,hV⟩ := hP
  have hNV : V.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hV
    simp [hV] at hN
  obtain ⟨w,hw⟩ := hNV
  let S : Submodule ℚ (J → ℚ) := Submodule.span ℚ ((fun v ↦ v - w) '' (V : Set (J → ℚ)))
  let T := (affineSpan ℝ P).direction
  have vP (v : J → ℚ) (hv : v ∈ V) : rationalPoint v ∈ P := by
    rw [hV]
    exact subset_convexHull ℝ _ ⟨v,hv,rfl⟩
  have hs (x : J → ℚ) (hx : x ∈ S) : rationalPoint x ∈ T := by
    change x ∈ Submodule.span ℚ _ at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v,hv,rfl⟩ := hx
      have hh := AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ P (vP v hv)) (subset_affineSpan ℝ P (vP w hw))
      change rationalPoint v - rationalPoint w ∈ T at hh
      have hR : rationalPoint (v-w) = rationalPoint v - rationalPoint w := by
        ext j
        simp [rationalPoint]
      rwa [hR]
    | zero =>
      have hz : rationalPoint (0 : J → ℚ) = 0 := by ext j; simp [rationalPoint]
      rw [hz]
      exact T.zero_mem
    | add x y _ _ hx hy =>
      have hxy : rationalPoint (x+y) = rationalPoint x + rationalPoint y := by
        ext j
        simp [rationalPoint]
      rw [hxy]
      exact T.add_mem hx hy
    | smul a x _ hx =>
      have hax : rationalPoint (a • x) = (a:ℝ) • rationalPoint x := by
        ext j
        simp [rationalPoint,Pi.smul_apply,smul_eq_mul]
      rw [hax]
      exact T.smul_mem _ hx
  have hS : S < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    have hT : T = ⊤ := by
      apply top_unique
      intro x _
      rw [← pi_decompose x]
      apply Submodule.sum_mem
      intro j _
      apply T.smul_mem
      have hh := hs (Pi.single j 1) (by rw [he]; trivial)
      have hr : rationalPoint (Pi.single j 1) = Pi.single j (1:ℝ) := by
        ext k
        by_cases h : k=j <;> simp [rationalPoint,h]
      rwa [hr] at hh
    apply hA
    have hw' := subset_affineSpan ℝ P (vP w hw)
    exact (AffineSubspace.eq_iff_direction_eq_of_mem hw'
      (AffineSubspace.mem_top ..)).mpr (by simpa only [AffineSubspace.direction_top] using hT)
  obtain ⟨g,hg,hker⟩ := S.exists_le_ker_of_lt_top hS
  let a (j : J) := g (Pi.single j 1)
  have he (v : J → ℚ) : g v = ∑ j, v j * a j := by
    have hh := congrArg g (pi_decompose v)
    simpa [a,map_sum,map_smul,smul_eq_mul] using hh.symm
  have hr (v : J → ℚ) : halfspaceRow a (rationalPoint v) = (g v:ℝ) := by
    rw [halfspaceRow_apply,he]
    simp only [Rat.cast_sum,Rat.cast_mul,rationalPoint,mul_comm]
  have ha : halfspaceRow a ≠ 0 := by
    intro hz
    apply hg
    apply LinearMap.ext
    intro x
    have H := hr x
    rw [hz,LinearMap.zero_apply] at H
    exact_mod_cast H.symm
  obtain ⟨s,f,_,hf,hScale⟩ := primitive_rational_row a ha
  have hfP : ∀ x ∈ P, halfspaceRow a x = (g w:ℝ) := by
    rw [hV]
    apply convexHull_min _ (convex_hyperplane (halfspaceRow a).isLinear _)
    rintro x ⟨v,hv,rfl⟩
    change halfspaceRow a (rationalPoint v) = _
    have hz : g (v-w) = 0 := hker (Submodule.subset_span ⟨v,hv,rfl⟩)
    rw [map_sub,sub_eq_zero] at hz
    rw [hr,hz]
  refine ⟨f,s*g w,hf,?_⟩
  intro x hx
  rw [hScale,hfP x hx,Rat.cast_mul]

/-- The lower-dimensional branch of the Ehrhart induction: the chart
keeps the same intrinsic dimension and the admissible multiplier chain,
and its denominator gate divides every retained coefficient period. -/
theorem reduce_proper_affine_ehrhart {J : Type*} [Fintype J] {P : Set (J → ℝ)}
    (hP : IsRationalPolytope P) (hN : P.Nonempty)
    (hA : affineSpan ℝ P ≠ ⊤)
    (r : ℕ) (hr : Module.finrank ℝ (affineSpan ℝ P).direction = r)
    (M : ℕ → ℕ) (hM : ∀ i ≤ r, 0 < M i ∧ AllFacesMeetLattice P i (M i))
    (hchain : ∀ i ≤ r, M r ∣ M i) :
    ∃ (d : ℕ) (Q : Set (Fin d → ℝ)) (b : ℚ),
      Fintype.card J = d+1 ∧ IsRationalPolytope Q ∧ Q.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ Q).direction = r ∧
      (∀ i ≤ r, b.den ∣ M i ∧ AllFacesMeetLattice Q i (M i)) ∧
      (∀ k : ℕ, 0 < k → (dilatedLattice k P).ncard =
        if b.den ∣ k then (dilatedLattice k Q).ncard else 0) := by
  obtain ⟨f,b,hf,hb⟩ := primitive_plane_exists hP hN hA
  obtain ⟨d,e,Q,hd,hQ,he,hcounts⟩ := primitive_plane_counts f hf P hP b hb
  have hQr : Module.finrank ℝ (affineSpan ℝ Q).direction = r :=
    (chart_finrank_eq e P Q b 1 one_ne_zero he).symm.trans hr
  have hNQ : Q.Nonempty := by
    have H := hN.image (extendIntegralEquiv ℝ e)
    rw [he] at H
    obtain ⟨_,x,hx,_⟩ := H
    exact ⟨x,hx⟩
  have hMr := hM r le_rfl
  have hW := hMr.2 P (.refl _) hN hr
  have hm : b.den ∣ M r := by
    obtain ⟨⟨z,hz⟩,_⟩ := (chart_affine_lattice_iff e P Q b 1 (M r) he).mp hW
    exact (rat_nat_mul_int_iff b (M r) hMr.1).mp ⟨z,by exact_mod_cast hz.symm⟩
  refine ⟨d,Q,b,hd,hQ,hNQ,hQr,?_,hcounts⟩
  intro i hi
  refine ⟨hm.trans (hchain i hi),?_⟩
  exact chart_faces_admissible e P Q b 1 one_ne_zero i (M i) (M i)
    (mul_one _) he (hM i hi).2

/-- The normalized base of a pyramid inherits the old multipliers
multiplied by the height. Divisibility is preserved by this common scaling. -/
theorem normalized_base_multipliers {J : Type*} [Fintype J] (f : (J → ℤ) →ₗ[ℤ] ℤ)
    (hf : Function.Surjective f) {F : Set (J → ℝ)}
    (hF : IsRationalPolytope F) (hN : F.Nonempty) (h : ℚ) (hh : 0 < h)
    (hplane : ∀ x ∈ F, realHeight f x = (h:ℝ))
    (r : ℕ) (hr : Module.finrank ℝ (affineSpan ℝ F).direction = r)
    (M : ℕ → ℕ) (hM : ∀ i ≤ r, 0 < M i ∧ AllFacesMeetLattice F i (M i))
    (hchain : ∀ j i, j ≤ i → i ≤ r → M i ∣ M j) :
    ∃ (d : ℕ) (e : (J → ℤ) ≃ₗ[ℤ] Option (Fin d) → ℤ)
      (Q : Set (Fin d → ℝ)) (s : ℕ → ℕ),
      Fintype.card J = d+1 ∧ IsRationalPolytope Q ∧ Q.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ Q).direction = r ∧
      extendIntegralEquiv ℝ e '' F = embedBase (h:ℝ) '' Q ∧
      (∀ i ≤ r, 0 < s i ∧ (s i:ℚ) = h*(M i:ℚ) ∧ AllFacesMeetLattice Q i (s i)) ∧
      ∀ j i, j ≤ i → i ≤ r → s i ∣ s j := by
  obtain ⟨d,e,Q,hd,hQ,he⟩ := primitive_normalized_base f hf F hF h hh hplane
  have he' : extendIntegralEquiv ℝ e '' F = heightGraph (h:ℝ) (h:ℝ) '' Q := by
    have H : ((heightGraph (h:ℝ) (h:ℝ) : (Fin d → ℝ) →ᵃ[ℝ] (Option (Fin d) → ℝ)) :
        (Fin d → ℝ) → (Option (Fin d) → ℝ)) = embedBase (h:ℝ) := by
      funext x
      exact heightGraph_eq_embedBase _ x
    rw [H]
    exact he
  have hR : (0:ℝ) < h := by exact_mod_cast hh
  have hQr : Module.finrank ℝ (affineSpan ℝ Q).direction = r :=
    (chart_finrank_eq e F Q h h hR.ne' he').symm.trans hr
  have hNQ : Q.Nonempty := by
    have H := hN.image (extendIntegralEquiv ℝ e)
    rw [he] at H
    obtain ⟨_,x,hx,_⟩ := H
    exact ⟨x,hx⟩
  have hW := (hM r le_rfl).2 F (.refl _) hN hr
  obtain ⟨⟨z,hz⟩,_⟩ := (chart_affine_lattice_iff e F Q h h (M r) he').mp hW
  have hz' : (z:ℚ) = h*(M r:ℚ) := by
    rw [mul_comm]
    exact_mod_cast hz
  let s (i : ℕ) := (⌊h*(M i:ℚ)⌋).toNat
  have hs (i : ℕ) (hi : i ≤ r) : (s i:ℚ) = h*(M i:ℚ) := by
    obtain ⟨t,ht⟩ := hchain i r hi le_rfl
    have he : h*(M i:ℚ) = ((z*(t:ℤ):ℤ):ℚ) := by
      rw [Int.cast_mul,Int.cast_natCast,hz',ht,Nat.cast_mul,mul_assoc]
    have hn : 0 ≤ h*(M i:ℚ) := by positivity
    have heading : Int.fract (h*(M i:ℚ)) = 0 := by rw [he,Int.fract_intCast]
    exact floor_natCast_eq_of_fract_zero _ heading hn
  refine ⟨d,e,Q,s,hd,hQ,hNQ,hQr,he,?_,?_⟩
  · intro i hi
    have hpos : (0:ℚ) < s i := (hs i hi).symm ▸ mul_pos hh (Nat.cast_pos.mpr (hM i hi).1)
    have hsc : ((M i:ℕ):ℝ)*(h:ℝ) = (s i:ℝ) := by
      rw [mul_comm]
      exact_mod_cast (hs i hi).symm
    exact ⟨by exact_mod_cast hpos,hs i hi,
      chart_faces_admissible e F Q h h hR.ne' i (M i) (s i) hsc he' (hM i hi).2⟩
  · intro j i hji hi
    obtain ⟨t,ht⟩ := hchain j i hji hi
    refine ⟨t,?_⟩
    have hq : (s j:ℚ) = (s i:ℚ)*(t:ℚ) := by
      rw [hs j (hji.trans hi),hs i hi,ht,Nat.cast_mul,mul_assoc]
    exact_mod_cast hq

#print axioms normalized_base_multipliers
#print axioms reduce_proper_affine_ehrhart
#print axioms primitive_plane_exists
end
end KiwiLean.R001
