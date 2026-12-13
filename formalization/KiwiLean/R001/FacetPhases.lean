import KiwiLean.R001.ConstantTop

/-! The exact fractional part contribution of an actual primitive facet
to the penultimate Ehrhart coefficient. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set Finset Polynomial
noncomputable section

theorem whole_period_of_model {E : ℤ → ℚ[X]} {r : ℕ} (M : ℕ → ℕ)
    (hEd : ∀ k, (E k).natDegree ≤ r)
    (hEp : ∀ i ≤ r, Function.Periodic (fun k : ℤ ↦ (E k).coeff i) (M i:ℤ))
    (hM : ∀ i ≤ r, M i ∣ M 0) : Function.Periodic E (M 0:ℤ) := by
  intro k
  ext j
  by_cases hj : j ≤ r
  · obtain ⟨q,hq⟩ := hM j hj
    have H := ((hEp j hj).nsmul q) k
    simpa only [hq,Int.natCast_mul,nsmul_eq_mul, mul_comm (M j:ℤ)] using H
  · exact coeff_period_above hEd (lt_of_not_ge hj) _ k

theorem facet_pyramid_phases {J : Type*} [Fintype J] (d : ℕ)
    (hJ : Fintype.card J = d+2)
    (F : Set (J → ℝ)) (hF : IsRationalPolytope F) (hn : F.Nonempty)
    (f : (J → ℤ) →ₗ[ℤ] ℤ) (hf : Function.Surjective f)
    (h : ℚ) (hh : 0 < h) (hplane : ∀ x ∈ F, realHeight f x = (h:ℝ))
    (hr : Module.finrank ℝ (affineSpan ℝ F).direction = d+1)
    (M : ℕ → ℕ) (hM : AdmissibleChain F (d+1) M) :
    ∃ (E O : ℤ → ℚ[X]) (W : ℚ),
      0 < W ∧ Function.Periodic E (M 0:ℤ) ∧ Function.Periodic O (M 0:ℤ) ∧
      (∀ k : ℕ, 0 < k → (E k).eval (k:ℚ) =
        (dilatedLattice k (radialPiece F (Set.Icc 0 1))).ncard) ∧
      (∀ k : ℕ, 0 < k → (O k).eval (k:ℚ) =
        (dilatedLattice k (radialPiece F (Set.Ico 0 1))).ncard) ∧
      ∀ k : ℤ,
        (E k).coeff (d+1) - (E 0).coeff (d+1) = -(W * Int.fract (h*k)) ∧
        (O k).coeff (d+1) - (O 0).coeff (d+1) = W * Int.fract (-(h*k)) := by
  obtain ⟨n,e,Q,s,hd,hQ,hQn,hQr,he,hs,hchain⟩ :=
    normalized_base_multipliers f hf hF hn h hh hplane (d+1) hr M hM.1 hM.2
  have hh' : n = d+1 := by omega
  subst n
  have hQdim : Module.finrank ℝ (affineSpan ℝ Q).direction = Fintype.card (Fin (d+1)) := by
    simpa only [Fintype.card_fin] using hQr
  have hQtop := dimension_eq_ambient_span_top hQn hQdim
  have hQconv : Convex ℝ Q := by
    obtain ⟨V,rfl⟩ := hQ
    exact convex_convexHull ℝ _
  have hQI := hQconv.interior_nonempty_iff_affineSpan_eq_top.mpr hQtop
  obtain ⟨G,A,hA,hGd,hGp,hGe⟩ := periodModel_full_positive (d+1) (by omega) Q hQ hQI s
    ⟨fun i hi ↦ ⟨(hs i hi).1,(hs i hi).2.2⟩,hchain⟩
  let B (i n : ℕ) : ℚ := (G (n:ℤ)).coeff i
  let D (n : ℕ) : ℚ := (dilatedLattice n Q).ncard
  have hp (i : ℕ) (hi : i ≤ d) : 0 < s i ∧ Function.Periodic (B i) (s i) := by
    have hir := hi.trans (Nat.le_succ d)
    refine ⟨(hs i hir).1,fun k ↦ ?_⟩
    change (G ((k+s i:ℕ):ℤ)).coeff i = _
    rw [Int.natCast_add]
    exact hGp i hir k
  have hc (n : ℕ) (hn : 0 < n) :
      D n = A*(n:ℚ)^(d+1) + ∑ i ∈ range (d+1), B i n*(n:ℚ)^i := by
    change ((dilatedLattice n Q).ncard:ℚ) = _
    rw [← hGe n hn,eval_eq_sum_range' (((hGd n).1).trans_lt (Nat.lt_succ_self _)),
      sum_range_succ,(hGd n).2]
    exact add_comm _ _
  have hp0 : 0 < M 0 := (hM.1 0 (by omega)).1
  have h0 : ∃ z : ℤ, h*(M 0:ℚ) = (z:ℚ) := by
    refine ⟨s 0,?_⟩
    rw [Int.cast_natCast,(hs 0 (by omega)).2.1]
  have htest (i) (hi : i ≤ d) : ∃ z : ℤ, h*(M 0:ℚ)/(s i:ℚ) = (z:ℚ) := by
    have hir := hi.trans (Nat.le_succ d)
    obtain ⟨q,hq⟩ := hM.2 0 i (Nat.zero_le _) hir
    refine ⟨q,?_⟩
    rw [div_eq_iff (by exact_mod_cast (hs i hir).1.ne'),Int.cast_natCast,
      (hs i hir).2.1,hq,Nat.cast_mul]
    ring
  obtain ⟨E,O,hE,hO,hEp,hOp,_,hphase⟩ :=
    integrate_pyramid_const_top_phase h hh d A B s D (M 0) hp0 hp h0 htest hc
  refine ⟨E,O,A*h^(d+1),by positivity,hEp,hOp,?_,?_,hphase⟩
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

private theorem nonsingleton_window {J : Type*} [Fintype J] {P : Set (J → ℝ)}
    (L : PrimitiveFacetList P) (hP : IsRationalPolytope P) (d : ℕ)
    (hJ : Fintype.card J = d+2)
    (M : ℕ → ℕ) (hM : AdmissibleChain P (d+2) M)
    (hb : ∀ i, L.height i ≠ 0) (S : Finset (Fin L.size)) (hn : S.Nonempty)
    (hm : S.card ≠ 1) (T : Set ℝ) (hT : T = Set.Icc 0 1 ∨ T = Set.Ico 0 1) :
    ∃ E : ℤ → ℚ[X], Function.Periodic E (M 0:ℤ) ∧
      (∀ k : ℕ, 0 < k → (E k).eval (k:ℚ) =
        (dilatedLattice k (radialPiece (⋂ i ∈ S, L.facet i) T)).ncard) ∧
      ∀ k, (E k).coeff (d+1) = (E 0).coeff (d+1) := by
  let F := ⋂ i ∈ S, L.facet i
  obtain he | hne := F.eq_empty_or_nonempty
  · have hh : (⋂ i ∈ S, L.facet i) = ∅ := he
    rw [hh]
    refine ⟨fun _ ↦ C 1,fun _ ↦ rfl,?_,fun _ ↦ rfl⟩
    intro k hk
    have H := radialPiece_empty_count (J := J) T k hk
    rw [H]
    simp
  have hF := L.intersection_exposed S hn
  have hRF := exposed_rational_face hP hF
  obtain ⟨i,hi⟩ := hn
  have hj : ∃ j ∈ S, i ≠ j := by
    by_contra! h
    apply hm
    have heq : S = {i} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨fun hj ↦ (h j hj).symm,fun hj ↦ hj ▸ hi⟩
    simp [heq]
  obtain ⟨j,hj,hij⟩ := hj
  let r := Module.finrank ℝ (affineSpan ℝ F).direction
  have hr' := L.intersection_dimension_lt S i j hi hj hij hne
  change r+1 < Fintype.card J at hr'
  have hr : r+1 ≤ d+1 := by omega
  have hsub : F ⊆ L.facet i := fun x hx ↦ mem_iInter.mp (mem_iInter.mp hx i) hi
  obtain ⟨f,hf,hh,hhF⟩ := L.positive_height_on i (hb i) hsub
  have hMF : AdmissibleChain F r M := by
    refine ⟨?_,fun j k hjk hk ↦ hM.2 j k hjk (by omega)⟩
    intro j hj
    have H := hM.1 j (by omega)
    exact ⟨H.1,allFacesMeetLattice_of_exposed hP hF j (M j) H.2⟩
  obtain ⟨E,O,A,hdeg,hper,hE,hO⟩ :=
    pyramid_models_from_lower (fun n _ ↦ mcmullen_periods n) F hRF hne f hf _ hh hhF r (d+2)
      rfl (by omega) M hMF hM.2
  have hp (i : ℕ) (hi : i ≤ d+2) : M i ∣ M 0 := hM.2 0 i (Nat.zero_le _) hi
  have H (X : ℤ → ℚ[X]) (hXd : ∀ k, (X k).natDegree ≤ r+1)
      (hXt : ∀ k, (X k).coeff (r+1) = A) :
      ∀ k, (X k).coeff (d+1) = (X 0).coeff (d+1) := by
    intro k
    by_cases h : r+1 = d+1
    · rw [← h,hXt,hXt]
    · have hlt : r+1 < d+1 := by omega
      rw [coeff_eq_zero_of_natDegree_lt ((hXd k).trans_lt hlt),
        coeff_eq_zero_of_natDegree_lt ((hXd 0).trans_lt hlt)]
  rcases hT with rfl | rfl
  · refine ⟨E,whole_period_of_model M (fun k ↦ (hdeg k).1.trans (by omega))
      (fun i hi ↦ (hper i hi).1) hp,hE,H E (fun k ↦ (hdeg k).1) (fun k ↦ (hdeg k).2.2.1)⟩
  · refine ⟨O,whole_period_of_model M (fun k ↦ (hdeg k).2.1.trans (by omega))
      (fun i hi ↦ (hper i hi).2) hp,hO,H O (fun k ↦ (hdeg k).2.1) (fun k ↦ (hdeg k).2.2.2)⟩

private theorem all_facet_windows {J : Type*} [Fintype J] {P : Set (J → ℝ)}
    (L : PrimitiveFacetList P) (hP : IsRationalPolytope P) (d : ℕ)
    (hJ : Fintype.card J = d+2)
    (M : ℕ → ℕ) (hM : AdmissibleChain P (d+2) M)
    (hb : ∀ i, L.height i ≠ 0) (i : Fin L.size) :
    ∃ (E O : ℤ → ℚ[X]) (W : ℚ),
      0 < W ∧ Function.Periodic E (M 0:ℤ) ∧ Function.Periodic O (M 0:ℤ) ∧
      (∀ k : ℕ, 0 < k → (E k).eval (k:ℚ) =
        (dilatedLattice k (radialPiece (L.facet i) (Set.Icc 0 1))).ncard) ∧
      (∀ k : ℕ, 0 < k → (O k).eval (k:ℚ) =
        (dilatedLattice k (radialPiece (L.facet i) (Set.Ico 0 1))).ncard) ∧
      (∀ k : ℤ, 0 < L.height i →
        (E k).coeff (d+1) - (E 0).coeff (d+1) = -(W * Int.fract (L.height i*k))) ∧
      ∀ k : ℤ, L.height i < 0 →
        (O k).coeff (d+1) - (O 0).coeff (d+1) = W * Int.fract (L.height i*k) := by
  have hF := L.facet_exposed i
  have hRF := exposed_rational_face hP hF
  obtain ⟨f,hf,hh,hplane⟩ := L.positive_height_on i (hb i) Subset.rfl
  have hr : Module.finrank ℝ (affineSpan ℝ (L.facet i)).direction = d+1 :=
    by have := L.facet_finrank i; omega
  have hMF : AdmissibleChain (L.facet i) (d+1) M := by
    refine ⟨?_,fun j k hjk hk ↦ hM.2 j k hjk (by omega)⟩
    intro j hj
    have H := hM.1 j (by omega)
    exact ⟨H.1,allFacesMeetLattice_of_exposed hP hF j (M j) H.2⟩
  obtain ⟨E,O,W,hW,hEp,hOp,hE,hO,hph⟩ :=
    facet_pyramid_phases d hJ (L.facet i) hRF (L.facet_nonempty i) f hf _ hh hplane hr M hMF
  refine ⟨E,O,W,hW,hEp,hOp,hE,hO,?_,?_⟩
  · intro k hk
    simpa only [abs_of_pos hk] using (hph k).1
  · intro k hk
    simpa only [abs_of_neg hk,neg_mul,neg_neg] using (hph k).2

private theorem sum_only_singletons {I A : Type*} [DecidableEq I] [AddCommMonoid A]
    (S : Finset I) (f : Finset I → A) (v : I → A)
    (hn : ∀ t, t.card ≠ 1 → f t = 0) (h1 : ∀ i, f {i} = v i) :
    (∑ t : S.powerset.filter (·.Nonempty), f t.val) = ∑ i ∈ S, v i := by
  classical
  change (∑ t ∈ (S.powerset.filter (·.Nonempty)).attach, f t.val) = _
  rw [sum_attach]
  calc
    _ = ∑ t ∈ S.powersetCard 1, f t := by
      symm
      refine sum_subset ?_ ?_
      · intro t h
        obtain ⟨ht,hc⟩ := Finset.mem_powersetCard.mp h
        exact mem_filter.mpr ⟨mem_powerset.mpr ht,card_pos.mp (by omega)⟩
      · intro t ht hn'
        exact hn t (fun h ↦ hn' (mem_powersetCard.mpr ⟨mem_powerset.mp (mem_filter.mp ht).1,h⟩))
    _ = _ := by
      rw [powersetCard_one,Finset.sum_map]
      exact sum_congr rfl fun i _ ↦ h1 i

private theorem window_sum_phase {J : Type*} [Fintype J] {P : Set (J → ℝ)}
    (L : PrimitiveFacetList P) (hP : IsRationalPolytope P) (d : ℕ)
    (hJ : Fintype.card J = d+2) (M : ℕ → ℕ) (hM : AdmissibleChain P (d+2) M)
    (hb : ∀ i, L.height i ≠ 0) (S : Finset (Fin L.size))
    (T : Set ℝ) (hT : T = Set.Icc 0 1 ∨ T = Set.Ico 0 1)
    (H : Fin L.size → ℤ → ℚ[X]) (v : Fin L.size → ℤ → ℚ)
    (hp : ∀ i ∈ S, Function.Periodic (H i) (M 0:ℤ))
    (hE : ∀ i ∈ S, ∀ k : ℕ, 0 < k → (H i k).eval (k:ℚ) =
      (dilatedLattice k (radialPiece (L.facet i) T)).ncard)
    (hPhase : ∀ i ∈ S, ∀ k : ℤ, (H i k).coeff (d+1) - (H i 0).coeff (d+1) = v i k) :
    ∃ G : ℤ → ℚ[X], Function.Periodic G (M 0:ℤ) ∧
      (∀ k : ℕ, 0 < k → (G k).eval (k:ℚ) =
        ∑ t : S.powerset.filter (·.Nonempty), (-1:ℚ)^(t.val.card+1) *
          ((dilatedLattice k (radialPiece (⋂ i ∈ t.val, L.facet i) T)).ncard:ℚ)) ∧
      ∀ k : ℤ, (G k).coeff (d+1) - (G 0).coeff (d+1) = ∑ i ∈ S, v i k := by
  classical
  let U := S.powerset.filter (·.Nonempty)
  have he (t : U) :
      ∃ (X : ℤ → ℚ[X]), Function.Periodic X (M 0:ℤ) ∧
        (∀ k : ℕ, 0 < k → (X k).eval (k:ℚ) =
          (dilatedLattice k (radialPiece (⋂ i ∈ t.val, L.facet i) T)).ncard) ∧
        (t.val.card ≠ 1 → ∀ k, (X k).coeff (d+1) = (X 0).coeff (d+1)) ∧
        ∀ i, t.val = {i} → ∀ k, (X k).coeff (d+1) - (X 0).coeff (d+1) = v i k := by
    have hsub := mem_powerset.mp (mem_filter.mp t.property).1
    have hne := (mem_filter.mp t.property).2
    by_cases h : t.val.card = 1
    · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
      have hiS := hsub (hi.symm ▸ mem_singleton_self i)
      refine ⟨H i,hp i hiS,?_,fun h' ↦ (h' h).elim,?_⟩
      · intro k hk
        have hI : (⋂ i ∈ t.val, L.facet i) = L.facet i := by
          rw [hi]
          ext x
          simp
        rw [hI]
        exact hE i hiS k hk
      · intro j hj k
        have hij : i=j := Finset.singleton_injective (hi.symm.trans hj)
        rw [← hij]
        exact hPhase i hiS k
    · obtain ⟨X,hX,hXe,hXphase⟩ := nonsingleton_window L hP d hJ M hM hb t.val hne h T hT
      exact ⟨X,hX,hXe,fun _ ↦ hXphase,fun i hi ↦ (h (by rw [hi,Finset.card_singleton])).elim⟩
  choose X hXp hXe hXz hXs using he
  let G (k : ℤ) := ∑ t : U, C ((-1:ℚ)^(t.val.card+1)) * X t k
  refine ⟨G,?_,?_,?_⟩
  · intro k
    unfold G
    exact sum_congr rfl fun t _ ↦ congrArg (C ((-1:ℚ)^(t.val.card+1)) * ·) (hXp t k)
  · intro k hk
    simp only [G,eval_finsetSum,eval_mul,eval_C]
    exact sum_congr rfl fun t _ ↦ congrArg (((-1:ℚ)^(t.val.card+1)) * ·) (hXe t k hk)
  · intro k
    let F (t : Finset (Fin L.size)) : ℚ := if h : t ∈ U then
      (-1:ℚ)^(t.card+1) * ((X ⟨t,h⟩ k).coeff (d+1) - (X ⟨t,h⟩ 0).coeff (d+1)) else 0
    have hf (t : Finset (Fin L.size)) (ht : t.card ≠ 1) : F t = 0 := by
      unfold F
      split_ifs with h
      · rw [hXz ⟨t,h⟩ ht k,sub_self,mul_zero]
      · rfl
    have hF (i : Fin L.size) : F {i} = if i ∈ S then v i k else 0 := by
      unfold F
      by_cases h : i ∈ S
      · have hh : ({i} : Finset (Fin L.size)) ∈ U := by simp [U,h]
        rw [dite_eq_left hh,ite_eq_left h,hXs ⟨{i},hh⟩ i rfl]
        norm_num
      · have hh : ({i} : Finset (Fin L.size)) ∉ U := by simp [U,h]
        simp only [dite_eq_right hh,ite_eq_right h]
    have hsums := sum_only_singletons S F (fun i ↦ if i ∈ S then v i k else 0) hf hF
    have hss : (∑ i ∈ S, (if i ∈ S then v i k else 0)) = ∑ i ∈ S, v i k :=
      sum_congr rfl fun i hi ↦ ite_eq_left hi
    rw [hss] at hsums
    simp only [G,finsetSum_coeff,coeff_C_mul,← Finset.sum_sub_distrib,← mul_sub]
    convert hsums using 1
    apply sum_congr rfl
    intro t _
    simp only [F,dite_eq_left t.property]

/-- Every primitive facet contributes a positive weight times its negative
fractional phase. This formula applies to the actual constituents of the
Ehrhart count, by periodic uniqueness. -/
theorem exterior_penultimate_formula {J : Type*} [Fintype J] {P : Set (J → ℝ)}
    (L : PrimitiveFacetList P) (hP : IsRationalPolytope P) (hN : P.Nonempty)
    (d : ℕ) (hJ : Fintype.card J = d+2)
    (M : ℕ → ℕ) (hM : AdmissibleChain P (d+2) M)
    (hb : ∀ i, L.height i ≠ 0) (hout : ∃ i, L.height i < 0)
    (E : ℤ → ℚ[X]) (hE : EhrhartPresentation P (M 0) E) :
    ∃ W : Fin L.size → ℚ, (∀ i, 0 < W i) ∧
      ∀ k : ℤ, (E k).coeff (d+1) - (E 0).coeff (d+1) =
        -∑ i, W i * Int.fract (L.height i*k) := by
  classical
  let Spos := (Finset.univ : Finset (Fin L.size)).filter fun i ↦ 0 < (L.height i:ℝ)
  let Sneg := (Finset.univ : Finset (Fin L.size)).filter fun i ↦ (L.height i:ℝ) < 0
  choose X Y W hW hXp hYp hXe hYe hXphase hYphase using
    (all_facet_windows L hP d hJ M hM hb)
  obtain ⟨G,hGp,hGe,hGphase⟩ := window_sum_phase L hP d hJ M hM hb Spos (Set.Icc 0 1) (Or.inl rfl)
    X (fun i k ↦ -(W i * Int.fract (L.height i*k))) (fun i _ ↦ hXp i) (fun i _ ↦ hXe i)
    (by intro i hi k; exact hXphase i k (by exact_mod_cast (Finset.mem_filter.mp hi).2))
  obtain ⟨H,hHp,hHe,hHphase⟩ := window_sum_phase L hP d hJ M hM hb Sneg (Set.Ico 0 1) (Or.inr rfl)
    Y (fun i k ↦ W i * Int.fract (L.height i*k)) (fun i _ ↦ hYp i) (fun i _ ↦ hYe i)
    (by intro i hi k; exact hYphase i k (by exact_mod_cast (Finset.mem_filter.mp hi).2))
  let Cnt (k : ℤ) := G k-H k
  have hCnt : Function.Periodic Cnt (M 0:ℤ) := by
    intro k
    exact congrArg₂ (· - ·) (hGp k) (hHp k)
  have hEq : Cnt = E := by
    apply periodic_polynomials_unique (M 0) (hM.1 0 (by omega)).1 Cnt E hCnt hE.1
    intro k hk
    change (G k-H k).eval (k:ℚ) = (E k).eval (k:ℚ)
    rw [eval_sub,hGe k hk,hHe k hk,hE.2 k hk]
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
    have heq := signed_lattice_expansion a b (he.symm ▸ hP) (he.symm ▸ hN) hBr
      (fun i ↦ (hS i).symm ▸ L.facet_nonempty i) k hk
    simp only [he,hS] at heq
    have Hq := congrArg (fun z : ℤ ↦ (z:ℚ)) heq
    push_cast at Hq
    exact Hq.symm
  refine ⟨W,hW,?_⟩
  intro k
  rw [← hEq]
  simp only [Cnt,coeff_sub]
  rw [show (G k).coeff (d+1) - (H k).coeff (d+1) -
      ((G 0).coeff (d+1) - (H 0).coeff (d+1)) =
      ((G k).coeff (d+1) - (G 0).coeff (d+1)) -
      ((H k).coeff (d+1) - (H 0).coeff (d+1)) by ring,hGphase,hHphase]
  rw [sum_neg_distrib,sub_eq_add_neg,← neg_add]
  congr 1
  have hs : Disjoint Spos Sneg := by
    refine Finset.disjoint_left.mpr fun i hi hj ↦ ?_
    exact ((mem_filter.mp hj).2.trans (mem_filter.mp hi).2).false
  have hu : Spos ∪ Sneg = Finset.univ := by
    ext i
    have hn : (L.height i:ℝ) ≠ 0 := by exact_mod_cast hb i
    refine iff_of_true (Finset.mem_union.mpr ?_) (Finset.mem_univ i)
    rcases lt_or_gt_of_ne hn.symm with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
  rw [← sum_union hs,hu]

#print axioms exterior_penultimate_formula
#print axioms all_facet_windows
#print axioms facet_pyramid_phases
end
end KiwiLean.R001
