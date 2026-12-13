import KiwiLean.Wave3_7RationalGraft
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Convex.Topology

/-! The leading term of the quasipolynomial from a full-dimensional,
bounded lattice-counting problem. -/
namespace KiwiLean.Wave3_7
open Set Finset Polynomial
noncomputable section
variable {J : Type*} [Fintype J]

private theorem coordinate_bound (K : Set (J → ℝ)) (hK : IsRationalPolytope K) :
    ∃ B : ℕ, ∀ x ∈ K, ∀ j, |x j| ≤ (B:ℝ) := by
  obtain ⟨V,rfl⟩ := hK
  have hc := ((V.finite_toSet.image rationalPoint).isCompact_convexHull ℝ)
  obtain ⟨b,hb⟩ := hc.isBounded.exists_norm_le
  obtain ⟨B,hB⟩ := exists_nat_gt b
  refine ⟨B,fun x hx j => (le_trans ?_ (hb x hx)).trans hB.le⟩
  have hi := (dist_pi_le_iff (dist_nonneg : 0 ≤ dist x 0)).mp (le_refl (dist x 0)) j
  simpa only [dist_zero_right,Pi.zero_apply,Real.norm_eq_abs] using hi

private theorem upper_lattice_count (K : Set (J → ℝ)) (hK : IsRationalPolytope K) :
    ∃ B : ℕ, ∀ k : ℕ, 0 < k → (dilatedLattice k K).Finite ∧
      (dilatedLattice k K).ncard ≤ ((2*B+1)*k)^Fintype.card J := by
  classical
  obtain ⟨B,hB⟩ := coordinate_bound K hK
  refine ⟨B,fun k hk => ?_⟩
  have hkr : (0:ℝ) < k := Nat.cast_pos.mpr hk
  let L := dilatedLattice k K
  have bounds (z : L) (j : J) : -(B*k:ℕ) ≤ z.val j ∧ z.val j ≤ (B*k:ℕ) := by
    have hz := hB ((k:ℝ)⁻¹ • castPoint z.val) z.property j
    change |(k:ℝ)⁻¹ * ((z.val j:ℤ):ℝ)| ≤ (B:ℝ) at hz
    rw [mul_comm,← div_eq_mul_inv,abs_div,abs_of_pos hkr,div_le_iff₀ hkr] at hz
    have hi := abs_le.mp hz
    push_cast
    exact ⟨by exact_mod_cast hi.1,by exact_mod_cast hi.2⟩
  let f (z : L) (j : J) : Fin (2*(B*k)+1) :=
    ⟨(z.val j + (B*k:ℕ)).toNat, by
      obtain ⟨hl,hu⟩ := bounds z j
      apply (Int.toNat_lt (by omega)).2
      push_cast at hl hu ⊢
      omega⟩
  have hfinj : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    funext j
    have h := congrArg (fun w : J → Fin (2*(B*k)+1) => (w j).val) heq
    change (x.val j+(B*k:ℕ)).toNat = (y.val j+(B*k:ℕ)).toNat at h
    have hx := (bounds x j).1
    have hy := (bounds y j).1
    omega
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective f hfinj),?_⟩
  have h := Nat.card_le_card_of_injective f hfinj
  rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin] at h
  apply h.trans
  apply Nat.pow_le_pow_left
  rw [Nat.add_mul,one_mul,Nat.mul_assoc]
  omega

/-- Every positive dilate of a rational polytope has finitely many lattice points. -/
theorem rational_dilatedLattice_finite (K : Set (J → ℝ)) (hK : IsRationalPolytope K)
    (k : ℕ) (hk : 0 < k) : (dilatedLattice k K).Finite :=
  ((upper_lattice_count K hK).choose_spec k hk).1

private theorem lower_lattice_count (K : Set (J → ℝ)) (hint : (interior K).Nonempty) :
    ∃ D₀ : ℕ, 0<D₀ ∧ ∀ D : ℕ, D₀≤D → ∀ t : ℕ, 0<t →
      (dilatedLattice (D*t) K).Finite →
      (t+1)^Fintype.card J ≤ (dilatedLattice (D*t) K).ncard := by
  classical
  obtain ⟨x,hx⟩ := hint
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨D₀,hD₀⟩ := exists_nat_gt (2/ε)
  have hD₀p : 0<D₀ := by
    exact_mod_cast (div_pos (by norm_num : (0:ℝ)<2) hε).trans hD₀
  refine ⟨D₀,hD₀p,fun D hD t ht hf => ?_⟩
  let k := D*t
  have hkp : 0<k := Nat.mul_pos (hD₀p.trans_le hD) ht
  have hkr : (0:ℝ)<k := Nat.cast_pos.mpr hkp
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hεD : (2:ℝ) < ε*D := by
    have hd := hD₀.trans_le (show (D₀:ℝ) ≤ D by exact_mod_cast hD)
    rw [div_lt_iff₀ hε,mul_comm] at hd
    exact hd
  have hlarge : (t:ℝ)+1 < ε*k := by
    have h := mul_lt_mul_of_pos_right hεD (Nat.cast_pos.mpr ht : (0:ℝ)<t)
    change (t:ℝ)+1 < ε*((D*t:ℕ):ℝ)
    push_cast
    linarith only [h,ht1]
  let f (u : J → Fin (t+1)) : dilatedLattice k K :=
    ⟨fun j => ⌊(k:ℝ)*x j⌋ + ((u j).val:ℤ),by
      apply hball
      rw [Metric.mem_ball,dist_pi_lt_iff hε]
      intro j
      have hu₀ : (0:ℝ) ≤ (u j).val := Nat.cast_nonneg _
      have hu₁ : ((u j).val:ℝ) < (t:ℝ)+1 := by exact_mod_cast (u j).isLt
      have hflooru := Int.floor_le ((k:ℝ)*x j)
      have hfloorl := Int.sub_one_lt_floor ((k:ℝ)*x j)
      change dist ((k:ℝ)⁻¹ * ((⌊(k:ℝ)*x j⌋ + (u j).val : ℤ):ℝ)) (x j) < ε
      rw [Real.dist_eq]
      push_cast
      have heq : (k:ℝ)⁻¹ * (↑⌊(k:ℝ)*x j⌋ + (u j).val) - x j =
          (↑⌊(k:ℝ)*x j⌋ + (u j).val - (k:ℝ)*x j)/(k:ℝ) := by
        field_simp
      rw [heq,abs_div,abs_of_pos hkr,div_lt_iff₀ hkr,abs_lt]
      constructor <;> linarith only [hfloorl,hflooru,hu₀,hu₁,hlarge,Nat.cast_nonneg (α := ℝ) t]⟩
  have hinj : Function.Injective f := by
    intro u v huv
    funext j
    apply Fin.ext
    have h := congrArg (fun z : dilatedLattice k K => z.val j) huv
    change ⌊(k:ℝ)*x j⌋ + ((u j).val:ℤ) = ⌊(k:ℝ)*x j⌋ + ((v j).val:ℤ) at h
    omega
  let : Finite (dilatedLattice k K) := hf.to_subtype
  have h := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin] at h
  exact h

private theorem eventually_sample (D : ℕ) (hD : 0<D) {f : ℚ → Prop}
    (h : ∀ᶠ x in Filter.atTop, f x) :
    ∃ t : ℕ, 0<t ∧ f ((D*t:ℕ):ℚ) := by
  obtain ⟨a,ha⟩ := Filter.eventually_atTop.mp h
  obtain ⟨t,ht⟩ := exists_nat_gt (max a (0:ℚ))
  have htp : 0<t := by exact_mod_cast (le_max_right a (0:ℚ)).trans_lt ht
  have htD : t ≤ D*t := by
    have hh := Nat.mul_le_mul_right t (show 1≤D by omega)
    simpa only [one_mul] using hh
  exact ⟨t,htp,ha _ ((le_max_left a (0:ℚ)).trans
    (ht.le.trans (by exact_mod_cast htD)))⟩

private theorem degree_le_of_sample_le (L R : ℚ[X]) (D : ℕ) (hD : 0<D)
    (hLd : 0<L.degree) (hLc : 0≤L.leadingCoeff)
    (hLR : ∀ t : ℕ, 0<t → L.eval ((D*t:ℕ):ℚ) ≤ R.eval ((D*t:ℕ):ℚ)) :
    L.degree ≤ R.degree := by
  by_contra! h
  have hd : 0<(L-R).degree := by rwa [degree_sub_eq_left_of_degree_lt h]
  have hc : 0≤(L-R).leadingCoeff := by rwa [leadingCoeff_sub_of_degree_lt h]
  have hev := ((L-R).tendsto_atTop_of_leadingCoeff_nonneg hd hc).eventually_gt_atTop 0
  obtain ⟨t,ht,hpos⟩ := eventually_sample D hD hev
  rw [eval_sub,sub_pos] at hpos
  exact (not_lt_of_ge (hLR t ht)) hpos

private theorem positive_leading_of_sample_pos (R : ℚ[X]) (D : ℕ) (hD : 0<D)
    (hRd : 0<R.degree) (hR : ∀ t : ℕ, 0<t → 0<R.eval ((D*t:ℕ):ℚ)) :
    0<R.leadingCoeff := by
  by_contra! h
  have hev := (R.tendsto_atBot_of_leadingCoeff_nonpos hRd h).eventually_lt_atBot 0
  obtain ⟨t,ht,hneg⟩ := eventually_sample D hD hev
  exact hneg.not_gt (hR t ht)

/-- A bounded rational polytope with nonempty interior has a positive
ordinary leading coefficient in the ambient dimension whenever its counts
are given by an ordinary polynomial and periodic lower-degree terms. -/
theorem leading_degree_of_periodic_count (K : Set (J → ℝ)) (hK : IsRationalPolytope K)
    (hint : (interior K).Nonempty) (hdim : 0<Fintype.card J)
    (Q : ℚ[X]) (F : ℕ → ℕ → ℚ) (period : ℕ → ℕ)
    (hper : ∀ j < Fintype.card J, 0<period j ∧ Function.Periodic (F j) (period j))
    (heq : ∀ k : ℕ, 0<k →
      ((dilatedLattice k K).ncard:ℚ) = Q.eval (k:ℚ) +
        ∑ j ∈ range (Fintype.card J), (k:ℚ)^j*F j k) :
    Q.natDegree = Fintype.card J ∧ 0<Q.coeff (Fintype.card J) := by
  let n := Fintype.card J
  obtain ⟨B,hB⟩ := upper_lattice_count K hK
  obtain ⟨D₀,hD₀,hLower⟩ := lower_lattice_count K hint
  let A := ∏ j ∈ range n, period j
  have hA : 0<A := prod_pos fun j hj => (hper j (mem_range.mp hj)).1
  let D := D₀*A
  have hD : 0<D := Nat.mul_pos hD₀ hA
  have hDD : D₀≤D := by
    have h := Nat.mul_le_mul_left D₀ (show 1≤A by omega)
    simpa only [Nat.mul_one] using h
  have phase (j : ℕ) (hj : j ∈ range n) (t : ℕ) : F j (D*t) = F j 0 := by
    have hdvd : period j ∣ A := dvd_prod_of_mem period hj
    obtain ⟨a,ha⟩ := hdvd
    have hm : D*t = (D₀*a*t)*period j := by dsimp only [D]; rw [ha]; ring
    rw [hm]
    exact (hper j (mem_range.mp hj)).2.nat_mul_eq _
  let E : ℚ[X] := ∑ j ∈ range n, monomial j (F j 0)
  let R := Q+E
  let L : ℚ[X] := C (((D:ℚ)⁻¹)^n)*X^n
  let U : ℚ[X] := C ((↑(2*B+1:ℕ):ℚ)^n)*X^n
  have hDR : (0:ℚ)<D := Nat.cast_pos.mpr hD
  have hLp : 0<((D:ℚ)⁻¹)^n := pow_pos (inv_pos.mpr hDR) _
  have hUp : 0<(↑(2*B+1:ℕ):ℚ)^n := by positivity
  have hLnd : L.natDegree = n := natDegree_C_mul_X_pow _ _ hLp.ne'
  have hUnd : U.natDegree = n := natDegree_C_mul_X_pow _ _ hUp.ne'
  have hLd : L.degree = n := by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (by rw [hLnd]; exact hdim)),hLnd]
  have hUd : U.degree = n := by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (by rw [hUnd]; exact hdim)),hUnd]
  have hLc : 0<L.leadingCoeff := by
    dsimp only [L]
    rwa [leadingCoeff_C_mul_X_pow]
  have hLval (t : ℕ) : L.eval ((D*t:ℕ):ℚ) = (t:ℚ)^n := by
    dsimp only [L]
    have hcast : ((D*t:ℕ):ℚ) = (D:ℚ)*(t:ℚ) := Nat.cast_mul D t
    rw [eval_mul,eval_C,eval_pow,eval_X,hcast,← mul_pow,← mul_assoc,
      inv_mul_cancel₀ hDR.ne',one_mul]
  have hUval (t : ℕ) : U.eval ((D*t:ℕ):ℚ) = (↑((2*B+1)*(D*t):ℕ):ℚ)^n := by
    dsimp only [U]
    simp only [eval_mul,eval_C,eval_pow,eval_X,← mul_pow,Nat.cast_mul]
  have hRval (t : ℕ) (ht : 0<t) :
      R.eval ((D*t:ℕ):ℚ) = ((dilatedLattice (D*t) K).ncard:ℚ) := by
    rw [heq _ (Nat.mul_pos hD ht)]
    dsimp only [R,E]
    rw [eval_add,eval_finsetSum]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [eval_monomial,phase j hj]
    ring
  have hLR (t : ℕ) (ht : 0<t) : L.eval ((D*t:ℕ):ℚ) ≤ R.eval ((D*t:ℕ):ℚ) := by
    rw [hLval,hRval t ht]
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ t) n).trans
      (hLower D hDD t ht (hB _ (Nat.mul_pos hD ht)).1)
  have hRU (t : ℕ) (ht : 0<t) : R.eval ((D*t:ℕ):ℚ) ≤ U.eval ((D*t:ℕ):ℚ) := by
    rw [hRval t ht,hUval]
    exact_mod_cast (hB _ (Nat.mul_pos hD ht)).2
  have hRd : 0<R.degree := by
    apply lt_of_lt_of_le _ (degree_le_of_sample_le L R D hD _ hLc.le hLR)
    all_goals rw [hLd]; exact_mod_cast hdim
  have hRc : 0<R.leadingCoeff := by
    refine positive_leading_of_sample_pos R D hD hRd fun t ht => lt_of_lt_of_le ?_ (hLR t ht)
    rw [hLval]
    exact pow_pos (Nat.cast_pos.mpr ht) _
  have hDeg : R.degree = n := by
    rw [← hUd]
    apply le_antisymm (degree_le_of_sample_le R U D hD hRd hRc.le hRU)
    rw [hUd,← hLd]
    exact degree_le_of_sample_le L R D hD (by rw [hLd]; exact_mod_cast hdim) hLc.le hLR
  have hRnd : R.natDegree = n := by
    have hnz : R ≠ 0 := leadingCoeff_ne_zero.mp hRc.ne'
    exact_mod_cast (degree_eq_natDegree hnz).symm.trans hDeg
  have hE : E.natDegree < n := by
    obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero hdim.ne'
    have hb : E.natDegree ≤ z := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      simp only [E,finsetSum_coeff]
      apply sum_eq_zero
      intro j hj
      apply coeff_monomial_of_ne
      have hh := mem_range.mp hj
      omega
    omega
  have hQnd : Q.natDegree = n := by
    have he : Q = R+(-E) := by dsimp only [R]; abel
    rw [he,natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_neg,hRnd]),hRnd]
  have hEn : E.coeff n = 0 := coeff_eq_zero_of_natDegree_lt hE
  rw [leadingCoeff,hRnd,show R.coeff n = Q.coeff n + E.coeff n from coeff_add _ _ _,hEn,add_zero] at hRc
  exact ⟨hQnd,hRc⟩

#print axioms leading_degree_of_periodic_count
end
end KiwiLean.Wave3_7
