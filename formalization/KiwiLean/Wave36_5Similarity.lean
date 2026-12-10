import KiwiLean.Wave36_5Optimal

namespace KiwiLean.Wave36_5Similarity
open Finset
open KiwiLean.Wave36_5Induction KiwiLean.Wave36_5Kendall KiwiLean.Wave36_5Hilbert KiwiLean.Wave36_5Orbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def sumLinear (n : ℕ) : EuclideanSpace ℝ (Fin (n+1)) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by exact sum_add_distrib
  map_smul' c x := by exact (mul_sum _ _ _).symm

noncomputable def plane (n : ℕ) := (sumLinear n).ker

private theorem simplex_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → E) (unit : ∀ i j, i ≠ j → ‖v i - v j‖ = 1)
    (w : ι → ℝ) (hw : ∑ i, w i = 0) :
    ‖∑ i, w i • v i‖ ^ 2 = (∑ i, (w i)^2) / 2 := by
  have h := inner_sum_smul_sum_smul_of_sum_eq_zero v hw v hw
  rw [real_inner_self_eq_norm_sq] at h
  have term (i j : ι) : w i * w j * (‖v i - v j‖ * ‖v i - v j‖) =
      w i * w j - (if j = i then w i ^ 2 else 0) := by
    by_cases e : j = i
    · subst j; simp [sq]
    · simp [e, unit i j (Ne.symm e)]
  simpa [term, Finset.sum_sub_distrib, ← Finset.mul_sum, hw] using h

noncomputable def simplexMap (n : ℕ) (c : Fin (n+1) → E)
    (hc : ∀ i j, i ≠ j → ‖c i-c j‖=1) : plane n →ₗᵢ[ℝ] E where
  toFun x := Real.sqrt 2 • ∑ i, (x.val i) • c i
  map_add' x y := by
    change Real.sqrt 2 • (∑ i, ((x.val i)+(y.val i)) • c i) = _
    simp only [add_smul,sum_add_distrib,smul_add]
  map_smul' a x := by
    change Real.sqrt 2 • (∑ i, (a*x.val i) • c i) = a • (Real.sqrt 2 • (∑ i, (x.val i) • c i))
    have h : (∑ i, (a*x.val i) • c i) = a • ∑ i, (x.val i) • c i := by
      rw [smul_sum]
      exact sum_congr rfl fun i _ => mul_smul a (x.val i) (c i)
    rw [h,smul_smul,smul_smul,mul_comm (Real.sqrt 2) a]
  norm_map' x := by
    change ‖Real.sqrt 2 • ∑ i, (x.val i) • c i‖ = ‖x.val‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_smul, mul_pow]
    have hn : (∑ i, x.val i)=0 := x.property
    rw [simplex_norm c hc _ hn,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg 2),
      Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    change _ = ‖x.val‖^2
    rw [EuclideanSpace.real_norm_sq_eq]
    ring

noncomputable def centeredOrbit {n : ℕ} (p : P n) : plane n :=
  ⟨WithLp.toLp 2 (fun i => (Real.sqrt 2)⁻¹ * (((p.symm i).val:ℝ)-(n:ℝ)/2)),by
    change (∑ i, (Real.sqrt 2)⁻¹ * (((p.symm i).val:ℝ)-(n:ℝ)/2))=0
    rw [← mul_sum,sum_sub_distrib,Equiv.sum_comp p.symm (fun i => (i.val:ℝ)),
      Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)),range_cast_sum]
    simp only [Nat.cast_succ,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring⟩

theorem assignment_edge_delta {n : ℕ} (c : Fin (n+1) → E)
    (p : P n) (i : Fin n) :
    (∑ z, ((((p*adjSwap i).symm z).val:ℝ)) • c z) -
      (∑ z, (((p.symm z).val:ℝ)) • c z) = c (p i.castSucc)-c (p i.succ) := by
  classical
  have E := Equiv.sum_comp p (fun z => ((((p*adjSwap i).symm z).val:ℝ)) • c z)
  have H := Equiv.sum_comp p (fun z => (((p.symm z).val:ℝ)) • c z)
  rw [← E,← H]
  have es : (adjSwap i).symm=adjSwap i := by simp [adjSwap]
  simp only [Equiv.symm_apply_apply]
  have term (z : Fin (n+1)) : (p*adjSwap i).symm (p z) = adjSwap i z := by
    change (adjSwap i).symm (p.symm (p z)) = _
    rw [es,p.symm_apply_apply]
  simp only [term, ← sum_sub_distrib, ← sub_smul]
  let a := i.castSucc
  let b := i.succ
  have ne : a ≠ b := by intro e; have hh := congrArg Fin.val e; simp [a,b] at hh
  have T (z : Fin (n+1)) :
      ((((adjSwap i z).val:ℝ)-z.val)) • c (p z) =
        (if z=a then c (p a) else 0) - (if z=b then c (p b) else 0) := by
    by_cases h : z=a
    · subst z
      simp only [a,b,adjSwap,Equiv.swap_apply_left,Fin.val_castSucc,Fin.val_succ,Nat.cast_succ,eq_self,
        ne,ite_true,ite_false,sub_zero]
      have h : ((i.val:ℝ)+1)-(i.val:ℝ)=1 := by ring
      rw [h,one_smul]
    · by_cases hh : z=b
      · subst z
        simp only [a,b,adjSwap,Equiv.swap_apply_right,Fin.val_castSucc,Fin.val_succ,Nat.cast_succ,
          ne.symm,eq_self,ite_false,ite_true,zero_sub]
        have h : (i.val:ℝ)-((i.val:ℝ)+1) = -1 := by ring
        rw [h,neg_one_smul]
      · have H : adjSwap i z = z := Equiv.swap_apply_of_ne_of_ne h hh
        simp [h,hh,H]
  simp only [T,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,a,b]

theorem optimal_similarity_of_antipodal (n : ℕ) (hn : 0 < n) (f : P n → E)
    (edge : ∀ p : P n, ∀ j : Fin n, ‖f (p*adjSwap j)-f p‖ ≤ 1)
    (anti : ∀ p : P n, (∑ j : Fin n, edgeWeight (n+1) (j.val+1)) ≤
      ‖f (p*Fin.revPerm)-f p‖^2) :
    ∃ (t : E) (Φ : plane n →ₗᵢ[ℝ] E), ∀ p, f p = t + Φ (centeredOrbit p) := by
  obtain ⟨unit,offset,c,expansion⟩ := optimal_rigidity_of_antipodal n hn f edge anti
  have hc (a b : Fin (n+1)) (h : a ≠ b) : ‖c a-c b‖=1 := by
    let i : Fin n := ⟨0,hn⟩
    have ne : i.castSucc ≠ i.succ := by intro e; have hh := congrArg Fin.val e; simp at hh
    obtain ⟨p,hp,hq⟩ := exists_perm_pair ne h
    have eq := unit p i
    rw [expansion (p*adjSwap i),expansion p,add_sub_add_left_eq_sub,assignment_edge_delta,hp,hq] at eq
    exact eq
  refine ⟨offset + ((n:ℝ)/2) • (∑ i, c i), simplexMap n c hc,fun p => ?_⟩
  rw [expansion p]
  change offset + _ = offset + ((n:ℝ)/2) • (∑ i, c i) + Real.sqrt 2 •
    ∑ i, ((Real.sqrt 2)⁻¹ * (((p.symm i).val:ℝ)-(n:ℝ)/2)) • c i
  simp_rw [mul_smul,← smul_sum]
  have hn2 : Real.sqrt (2:ℝ) ≠ 0 := by positivity
  rw [smul_smul,mul_inv_cancel₀ hn2,one_smul]
  simp_rw [sub_smul,sum_sub_distrib,← smul_sum]
  abel

#print axioms optimal_similarity_of_antipodal

theorem optimal_similarity (n : ℕ) (hn : 0 < n) (f : P n → E)
    (edge : ∀ p : P n, ∀ j : Fin n, ‖f (p*adjSwap j)-f p‖ ≤ 1)
    (D : ℝ) (hd : D^2 = 3*((n:ℝ)+1)*(n:ℝ)/(2*((n:ℝ)+2)))
    (lower : ∀ p q : P n, ((swapGraph n).dist p q : ℝ) ≤ D*‖f q-f p‖) :
    ∃ (t : E) (Φ : plane n →ₗᵢ[ℝ] E), ∀ p, f p = t + Φ (centeredOrbit p) := by
  let W := ((n:ℝ)+1)*(n:ℝ)*((n:ℝ)+2)/6
  have hp : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hD : 0 < D^2 := by rw [hd]; positivity
  apply optimal_similarity_of_antipodal n hn f edge
  intro p
  rw [weight_total]
  have step : ((n:ℝ)+1)*n ≤ 2*((swapGraph n).dist p (p*Fin.revPerm):ℝ) := by
    exact_mod_cast reversal_dist_lower n p
  have H := lower p (p*Fin.revPerm)
  let a := ((n:ℝ)+1)*(n:ℝ)/2
  have ha : 0≤a := by unfold a; positivity
  have e : a ≤ D*‖f (p*Fin.revPerm)-f p‖ := by unfold a; linarith
  have h := pow_le_pow_left₀ ha e 2
  rw [mul_pow] at h
  have hw : D^2*W = a^2 := by
    rw [hd]
    unfold W a
    have ne : (n:ℝ)+2 ≠ 0 := by positivity
    field_simp
    ring
  change W ≤ _
  exact le_of_mul_le_mul_left (hw.trans_le h) hD

theorem centeredOrbit_dist {n : ℕ} (p q : P n) :
    ‖centeredOrbit p-centeredOrbit q‖ = ‖normalized p-normalized q‖ := by
  change ‖(centeredOrbit p).val-(centeredOrbit q).val‖ = _
  congr 1
  ext i
  change (Real.sqrt 2)⁻¹ * (((p.symm i).val:ℝ)-(n:ℝ)/2) -
    (Real.sqrt 2)⁻¹ * (((q.symm i).val:ℝ)-(n:ℝ)/2) =
    (Real.sqrt 2)⁻¹ * ((p.symm i).val:ℝ) - (Real.sqrt 2)⁻¹ * ((q.symm i).val:ℝ)
  ring

theorem centeredOrbit_realizes_congruent {n : ℕ} (t : E) (Φ : plane n →ₗᵢ[ℝ] E) (p q : P n) :
    ‖(t+Φ (centeredOrbit p))-(t+Φ (centeredOrbit q))‖ =
      ‖normalized p-normalized q‖ := by
  rw [add_sub_add_left_eq_sub,← map_sub,Φ.norm_map,centeredOrbit_dist]

#print axioms optimal_similarity
#print axioms centeredOrbit_realizes_congruent

/-- Undo the edge normalization: any optimal map is the standard centered
orbit followed by a translation, a positive scale and a linear isometry. -/
theorem optimal_unnormalized_similarity (n : ℕ) (hn : 0 < n) (f : P n → E)
    (L U : ℝ) (Lp : 0 < L)
    (edge : ∀ p : P n, ∀ j : Fin n, ‖f (p*adjSwap j)-f p‖ ≤ L)
    (hd : (L*U)^2 = 3*((n:ℝ)+1)*(n:ℝ)/(2*((n:ℝ)+2)))
    (lower : ∀ p q : P n, ((swapGraph n).dist p q : ℝ) ≤ U*‖f q-f p‖) :
    ∃ (t : E) (Φ : plane n →ₗᵢ[ℝ] E), ∀ p, f p = t + L • Φ (centeredOrbit p) := by
  let g (p : P n) := L⁻¹ • f p
  have eNorm (p q : P n) : ‖g q-g p‖ = L⁻¹*‖f q-f p‖ := by
    unfold g
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr Lp)]
  have he (p : P n) (j : Fin n) : ‖g (p*adjSwap j)-g p‖ ≤ 1 := by
    rw [eNorm,← inv_mul_cancel₀ Lp.ne']
    exact mul_le_mul_of_nonneg_left (edge p j) (inv_nonneg.mpr Lp.le)
  have he' (p q : P n) : ((swapGraph n).dist p q : ℝ) ≤ (L*U)*‖g q-g p‖ := by
    rw [eNorm]
    have w : (L*U)*(L⁻¹*‖f q-f p‖)=U*‖f q-f p‖ := by
      field_simp
    rw [w]
    exact lower p q
  obtain ⟨t,Φ,h⟩ := optimal_similarity n hn g he (L*U) hd he'
  refine ⟨L • t,Φ,fun p => ?_⟩
  have e := congrArg (fun x : E => L • x) (h p)
  unfold g at e
  simpa only [smul_smul,mul_inv_cancel₀ Lp.ne',one_smul,smul_add] using e

#print axioms optimal_unnormalized_similarity
end KiwiLean.Wave36_5Similarity
