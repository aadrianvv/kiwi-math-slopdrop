import KiwiLean.R001.RationalAffinePlane
import KiwiLean.R001.ExteriorLatticeOrigin
import KiwiLean.R001.FacetIntersections

/-! The McMullen-type period bound via signed pyramids. We keep admissible
multiplier chains, so no minimality hypothesis is needed in the induction. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set Finset Polynomial
noncomputable section

def AdmissibleChain {J : Type*} [Fintype J] (P : Set (J → ℝ)) (r : ℕ) (M : ℕ → ℕ) : Prop :=
  (∀ i ≤ r, 0 < M i ∧ AllFacesMeetLattice P i (M i)) ∧
  ∀ j i, j ≤ i → i ≤ r → M i ∣ M j

def PeriodModel {J : Type*} [Fintype J] (P : Set (J → ℝ)) (r : ℕ) (M : ℕ → ℕ) : Prop :=
  ∃ E : ℤ → ℚ[X],
    (∀ k, (E k).natDegree ≤ r) ∧
    (∀ i ≤ r, Function.Periodic (fun k : ℤ ↦ (E k).coeff i) (M i:ℤ)) ∧
    ∀ k : ℕ, 0 < k → (E k).eval (k:ℚ) = (dilatedLattice k P).ncard

def AmbientPeriodClaim (n : ℕ) : Prop :=
  ∀ (P : Set (Fin n → ℝ)), IsRationalPolytope P →
    ∀ (r : ℕ), Module.finrank ℝ (affineSpan ℝ P).direction = r →
    ∀ M : ℕ → ℕ, AdmissibleChain P r M → PeriodModel P r M

theorem affine_rank_le_ambient {J : Type*} [Fintype J] (P : Set (J → ℝ)) :
    Module.finrank ℝ (affineSpan ℝ P).direction ≤ Fintype.card J := by
  simpa only [Module.finrank_pi] using ((affineSpan ℝ P).direction.finrank_le :
    Module.finrank ℝ (affineSpan ℝ P).direction ≤ Module.finrank ℝ (J → ℝ))

theorem coeff_period_above {E : ℤ → ℚ[X]} {r : ℕ}
    (hd : ∀ k, (E k).natDegree ≤ r) {i : ℕ} (hi : r < i) (t : ℤ) :
    Function.Periodic (fun k : ℤ ↦ (E k).coeff i) t := by
  intro k
  change (E (k+t)).coeff i = (E k).coeff i
  rw [coeff_eq_zero_of_natDegree_lt ((hd (k+t)).trans_lt hi),
    coeff_eq_zero_of_natDegree_lt ((hd k).trans_lt hi)]

/-- Applying the induction hypothesis to an actual height chart supplies
both window conventions, including the coefficient periods in the ambient
body's original units. -/
theorem pyramid_models_from_lower {J : Type*} [Fintype J]
    (lower : ∀ n < Fintype.card J, AmbientPeriodClaim n)
    (F : Set (J → ℝ)) (hF : IsRationalPolytope F) (hn : F.Nonempty)
    (f : (J → ℤ) →ₗ[ℤ] ℤ) (hf : Function.Surjective f)
    (h : ℚ) (hh : 0 < h) (hplane : ∀ x ∈ F, realHeight f x = (h:ℝ))
    (r N : ℕ) (hr : Module.finrank ℝ (affineSpan ℝ F).direction = r)
    (hRN : r+1 ≤ N) (M : ℕ → ℕ) (hM : AdmissibleChain F r M)
    (hchain : ∀ j i, j ≤ i → i ≤ N → M i ∣ M j) :
    ∃ (E O : ℤ → ℚ[X]) (A : ℚ),
      (∀ k, (E k).natDegree ≤ r+1 ∧ (O k).natDegree ≤ r+1 ∧
        (E k).coeff (r+1) = A ∧ (O k).coeff (r+1) = A) ∧
      (∀ j ≤ N, Function.Periodic (fun k : ℤ ↦ (E k).coeff j) (M j:ℤ) ∧
        Function.Periodic (fun k : ℤ ↦ (O k).coeff j) (M j:ℤ)) ∧
      (∀ k : ℕ, 0 < k → (E k).eval (k:ℚ) =
        (dilatedLattice k (radialPiece F (Icc 0 1))).ncard) ∧
      ∀ k : ℕ, 0 < k → (O k).eval (k:ℚ) =
        (dilatedLattice k (radialPiece F (Ico 0 1))).ncard := by
  obtain ⟨d,e,Q,s,hd,hQ,_,hQr,he,hs,hchain'⟩ :=
    normalized_base_multipliers f hf hF hn h hh hplane r hr M hM.1 hM.2
  obtain ⟨G,hGd,hGp,hGe⟩ :=
    lower d (by omega) Q hQ r hQr s ⟨fun i hi ↦ ⟨(hs i hi).1,(hs i hi).2.2⟩,hchain'⟩
  let B (i n : ℕ) : ℚ := (G (n:ℤ)).coeff i
  let D (n : ℕ) : ℚ := (dilatedLattice n Q).ncard
  have hp (i : ℕ) (hi : i ≤ r) : 0 < s i ∧ Function.Periodic (B i) (s i) := by
    refine ⟨(hs i hi).1,fun k ↦ ?_⟩
    change (G ((k+s i:ℕ):ℤ)).coeff i = _
    rw [Int.natCast_add]
    exact hGp i hi k
  have hc (n : ℕ) (hn : 0 < n) :
      D n = ∑ i ∈ range (r+1), B i n*(n:ℚ)^i := by
    change ((dilatedLattice n Q).ncard:ℚ) = _
    rw [← hGe n hn,eval_eq_sum_range' ((hGd n).trans_lt (Nat.lt_succ_self _))]
  obtain ⟨E,O,A,hE,hO,hdeg,hper,_⟩ := integrate_pyramid_profiles h hh r B s D hp hc
  refine ⟨E,O,A,hdeg,?_,?_,?_⟩
  · intro j _
    by_cases hj : j ≤ r
    · have htest (i) (hji : j ≤ i) (hir : i ≤ r) :
        ∃ z : ℤ, h*(M j:ℤ)/(s i:ℚ) = (z:ℚ) := by
        obtain ⟨q,hq⟩ := hchain j i hji (by omega)
        refine ⟨q,?_⟩
        rw [Int.cast_natCast,div_eq_iff (by exact_mod_cast (hs i hir).1.ne'),
          Int.cast_natCast,(hs i hir).2.1,hq,Nat.cast_mul]
        ring
      exact hper j hj _ htest
    · by_cases he' : j = r+1
      · subst j
        exact ⟨fun k ↦ ((hdeg (k+_)).2.2.1.trans ((hdeg k).2.2.1).symm),
          fun k ↦ ((hdeg (k+_)).2.2.2.trans ((hdeg k).2.2.2).symm)⟩
      · have hk' : r+1 < j := by omega
        exact ⟨coeff_period_above (fun k ↦ (hdeg k).1) hk' _,
          coeff_period_above (fun k ↦ (hdeg k).2.1) hk' _⟩
  · intro k hk
    rw [hE k hk,(pyramid_counts_of_chart e F Q h hh hQ he k hk).1]
    have hc' : (k:ℝ)*(h:ℝ) = ((h*(k:ℚ):ℚ):ℝ) := by push_cast; ring
    rw [hc',Rat.floor_cast]
    simp [D]
  · intro k hk
    rw [hO k hk,(pyramid_counts_of_chart e F Q h hh hQ he k hk).2]
    have hc' : (k:ℝ)*(h:ℝ) = ((h*(k:ℚ):ℚ):ℝ) := by push_cast; ring
    rw [hc',Rat.ceil_cast]
    simp [D]

theorem radialPiece_empty_count {J : Type*} (T : Set ℝ) (k : ℕ) (hk : 0 < k) :
    (dilatedLattice k (radialPiece (∅ : Set (J → ℝ)) T)).ncard = 1 := by
  have h : radialPiece (∅ : Set (J → ℝ)) T = {0} := by
    ext x
    simp [radialPiece]
  rw [h]
  have hz : dilatedLattice k ({0} : Set (J → ℝ)) = {0} := by
    ext z
    change (k:ℝ)⁻¹ • castPoint z ∈ ({0} : Set (J → ℝ)) ↔ z ∈ ({0} : Set (J → ℤ))
    simp only [mem_singleton_iff,smul_eq_zero,inv_eq_zero,Nat.cast_eq_zero,hk.ne',false_or]
    constructor
    · intro he
      funext j
      have hh := congrFun he j
      change (z j:ℝ) = 0 at hh
      exact_mod_cast hh
    · rintro rfl
      funext j
      simp [castPoint]
  rw [hz,ncard_singleton]

private theorem signed_piece_model {J : Type*} [Fintype J] {P : Set (J → ℝ)}
    (L : PrimitiveFacetList P) (hP : IsRationalPolytope P)
    (lower : ∀ n < Fintype.card J, AmbientPeriodClaim n)
    (M : ℕ → ℕ) (hM : AdmissibleChain P (Fintype.card J) M)
    (hb : ∀ i, L.height i ≠ 0) (S : Finset (Fin L.size)) (hn : S.Nonempty)
    (closed : Bool) :
    PeriodModel (radialPiece (⋂ i ∈ S, L.facet i)
      (if closed then Icc 0 1 else Ico 0 1)) (Fintype.card J) M := by
  let F := ⋂ i ∈ S, L.facet i
  change PeriodModel (radialPiece F (if closed then Icc 0 1 else Ico 0 1)) _ _
  obtain he | hne := F.eq_empty_or_nonempty
  · rw [he]
    refine ⟨fun _ ↦ C 1,by simp,fun _ _ _ ↦ rfl,?_⟩
    intro k hk
    rw [radialPiece_empty_count _ k hk]
    simp
  have hF := L.intersection_exposed S hn
  have hRF := exposed_rational_face hP hF
  obtain ⟨i,hi⟩ := hn
  have hsub : F ⊆ L.facet i := fun x hx ↦ mem_iInter.mp (mem_iInter.mp hx i) hi
  obtain ⟨f,hf,hh,hhF⟩ := L.positive_height_on i (hb i) hsub
  let r := Module.finrank ℝ (affineSpan ℝ F).direction
  have hl : r ≤ Module.finrank ℝ (affineSpan ℝ (L.facet i)).direction :=
    Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono ℝ hsub))
  have hr : r+1 ≤ Fintype.card J := by have := L.facet_finrank i; omega
  have hMF : AdmissibleChain F r M := by
    refine ⟨?_,fun j k hjk hk ↦ hM.2 j k hjk (by omega)⟩
    intro j hj
    have H := hM.1 j (by omega)
    exact ⟨H.1,allFacesMeetLattice_of_exposed hP hF j (M j) H.2⟩
  obtain ⟨E,O,_,hdeg,hper,hE,hO⟩ :=
    pyramid_models_from_lower lower F hRF hne f hf _ hh hhF r _ rfl hr M hMF hM.2
  cases closed
  · exact ⟨O,fun k ↦ (hdeg k).2.1.trans hr,fun j hj ↦ (hper j hj).2,hO⟩
  · exact ⟨E,fun k ↦ (hdeg k).1.trans hr,fun j hj ↦ (hper j hj).1,hE⟩

/-- The signed finite expansion preserves all coefficient periods. -/
theorem exterior_period_model {J : Type*} [Fintype J] {P : Set (J → ℝ)}
    (L : PrimitiveFacetList P) (hP : IsRationalPolytope P) (hn : P.Nonempty)
    (lower : ∀ n < Fintype.card J, AmbientPeriodClaim n)
    (M : ℕ → ℕ) (hM : AdmissibleChain P (Fintype.card J) M)
    (hb : ∀ i, L.height i ≠ 0) (hout : ∃ i, L.height i < 0) :
    PeriodModel P (Fintype.card J) M := by
  classical
  let Spos := (Finset.univ : Finset (Fin L.size)).filter fun i ↦ 0 < (L.height i:ℝ)
  let Sneg := (Finset.univ : Finset (Fin L.size)).filter fun i ↦ (L.height i:ℝ) < 0
  let IP := Spos.powerset.filter (·.Nonempty)
  let IN := Sneg.powerset.filter (·.Nonempty)
  have PP (t : IP) := signed_piece_model L hP lower M hM hb t.val
    (Finset.mem_filter.mp t.property).2 true
  have PN (t : IN) := signed_piece_model L hP lower M hM hb t.val
    (Finset.mem_filter.mp t.property).2 false
  choose E hEd hEp hEe using PP
  choose O hOd hOp hOe using PN
  let H (k : ℤ) := (∑ t : IP, C ((-1:ℚ)^(t.val.card+1)) * E t k) -
    ∑ t : IN, C ((-1:ℚ)^(t.val.card+1)) * O t k
  refine ⟨H,?_,?_,?_⟩
  · intro k
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have Hpos : (∑ t : IP, C ((-1:ℚ)^(t.val.card+1)) * E t k).coeff j = 0 := by
      rw [finsetSum_coeff]
      apply sum_eq_zero
      intro t _
      rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt ((hEd t k).trans_lt hj),mul_zero]
    have Hneg : (∑ t : IN, C ((-1:ℚ)^(t.val.card+1)) * O t k).coeff j = 0 := by
      rw [finsetSum_coeff]
      apply sum_eq_zero
      intro t _
      rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt ((hOd t k).trans_lt hj),mul_zero]
    simp only [H,coeff_sub,Hpos,Hneg,sub_zero]
  · intro j hj k
    change (H (k+(M j:ℤ))).coeff j = (H k).coeff j
    simp only [H,coeff_sub,finsetSum_coeff,coeff_C_mul]
    congr 1
    · apply sum_congr rfl
      intro t _
      exact congrArg (((-1:ℚ)^(t.val.card+1)) * ·) (hEp t j hj k)
    · apply sum_congr rfl
      intro t _
      exact congrArg (((-1:ℚ)^(t.val.card+1)) * ·) (hOp t j hj k)
  · intro k hk
    let a (i : Fin L.size) := realHeight (L.row i)
    let b (i : Fin L.size) : ℝ := L.height i
    have he : inequalityBody a b = P := L.membership.symm
    have hS (i : Fin L.size) : supportFace a b i = L.facet i := by
      ext x
      change x ∈ inequalityBody a b ∧ a i x = b i ↔ x ∈ P ∧ a i x = b i
      rw [he]
    have hBr : ∃ i, b i < 0 := by
      obtain ⟨i,hi⟩ := hout
      exact ⟨i,by change (L.height i:ℝ) < 0; exact_mod_cast hi⟩
    have heq := signed_lattice_expansion a b (he.symm ▸ hP) (he.symm ▸ hn) hBr
      (fun i ↦ (hS i).symm ▸ L.facet_nonempty i) k hk
    simp only [he,hS] at heq
    have Hq := congrArg (fun z : ℤ ↦ (z:ℚ)) heq
    push_cast at Hq
    simp only [H,eval_sub,eval_finsetSum,eval_mul,eval_C]
    rw [Hq]
    congr 1
    · apply sum_congr rfl
      intro t _
      rw [hEe t k hk]
      rfl
    · apply sum_congr rfl
      intro t _
      rw [hOe t k hk]
      rfl

private theorem proper_affine_period_model {J : Type*} [Fintype J]
    {P : Set (J → ℝ)} (hP : IsRationalPolytope P) (hn : P.Nonempty)
    (hA : affineSpan ℝ P ≠ ⊤)
    (lower : ∀ n < Fintype.card J, AmbientPeriodClaim n)
    (r : ℕ) (hr : Module.finrank ℝ (affineSpan ℝ P).direction = r)
    (M : ℕ → ℕ) (hM : AdmissibleChain P r M) : PeriodModel P r M := by
  obtain ⟨d,Q,b,hd,hQ,_,hQr,hs,hCount⟩ := reduce_proper_affine_ehrhart hP hn hA r hr M hM.1
    (fun i hi ↦ hM.2 i r hi le_rfl)
  obtain ⟨E,hEd,hEp,hEe⟩ := lower d (by omega) Q hQ r hQr M
    ⟨fun i hi ↦ ⟨(hM.1 i hi).1,(hs i hi).2⟩,hM.2⟩
  refine ⟨gateProfile b.den E,?_,?_,?_⟩
  · intro k
    unfold gateProfile
    split_ifs
    · exact hEd k
    · simp
  · intro i hi
    exact gateProfile_coeff_periodic b.den E i (M i:ℤ) (by exact_mod_cast (hs i hi).1)
      (hEp i hi)
  · intro k hk
    rw [hCount k hk]
    unfold gateProfile
    simp only [Int.natCast_dvd_natCast]
    split_ifs
    · exact hEe k hk
    · simp

private theorem period_model_zero_ambient {P : Set (Fin 0 → ℝ)}
    (hn : P.Nonempty) (r : ℕ) (M : ℕ → ℕ) : PeriodModel P r M := by
  obtain ⟨p,hp⟩ := hn
  have hP : P = Set.univ := by
    ext x
    rw [Subsingleton.elim x p]
    exact iff_of_true hp (mem_univ _)
  have H (k : ℕ) : dilatedLattice k P = Set.univ := by
    rw [hP]
    ext x
    exact iff_of_true (mem_univ _) (mem_univ _)
  refine ⟨fun _ ↦ C 1,by simp,fun _ _ _ ↦ rfl,?_⟩
  intro k _
  rw [H k]
  simp [Set.ncard_univ]

/-- Every coefficient of the actual positive-dilation Ehrhart count has
each admissible face-index multiplier as a period in its degree. -/
theorem mcmullen_periods : ∀ n : ℕ, AmbientPeriodClaim n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hP r hr M hM
    obtain he | hn := P.eq_empty_or_nonempty
    · rw [he]
      refine ⟨fun _ ↦ 0,by simp,fun _ _ _ ↦ rfl,?_⟩
      intro k _
      simp [dilatedLattice]
    · cases n with
      | zero => exact period_model_zero_ambient hn r M
      | succ n =>
        have hin : ∀ d < Fintype.card (Fin (n+1)), AmbientPeriodClaim d := by
          simpa using ih
        by_cases hA : affineSpan ℝ P = ⊤
        · have hr' : r = Fintype.card (Fin (n+1)) := by
            rw [hA,AffineSubspace.direction_top,finrank_top,Module.finrank_pi] at hr
            exact hr.symm
          have hConv : Convex ℝ P := by
            obtain ⟨V,rfl⟩ := hP
            exact convex_convexHull ℝ _
          have hint := hConv.interior_nonempty_iff_affineSpan_eq_top.mpr hA
          have hMn : AdmissibleChain P (Fintype.card (Fin (n+1))) M := hr' ▸ hM
          obtain ⟨Q,L,hQ,hQn,hb,hout,hcount,hface⟩ := exterior_represented_polytope hP hint
          have hMQ : AdmissibleChain Q (Fintype.card (Fin (n+1))) M :=
            ⟨fun i hi ↦ ⟨(hMn.1 i hi).1,(hface i _).mpr (hMn.1 i hi).2⟩,hMn.2⟩
          obtain ⟨E,hEd,hEp,hEe⟩ := exterior_period_model L hQ hQn hin M hMQ hb hout
          refine ⟨E,fun k ↦ hr' ▸ hEd k,fun i hi ↦ hEp i (hr' ▸ hi),?_⟩
          intro k hk
          exact (hEe k hk).trans (by rw [hcount k hk])
        · exact proper_affine_period_model hP hn hA hin r hr M hM

#print axioms mcmullen_periods
#print axioms pyramid_models_from_lower
end
end KiwiLean.R001
