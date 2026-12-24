import KiwiLean.R411.NearProduct

/-! # The stationarity remainder in (8) and (10)

The two-point product estimate provides a short proof of monotonicity.
Only two powers are needed to absorb the change in the prefactor.
-/

noncomputable section
namespace KiwiLean.R411.Nodes
open Real Finset

variable {ι : Type*} [Fintype ι] {u : ι → ℝ} {B t s r w w' : ℝ}

theorem product_ratio (mean : ∑ i, u i = Fintype.card ι * B) (count : 2 ≤ Fintype.card ι)
    (hs : 0 ≤ s) (st : s ≤ t) (hu : ∀ i, t < u i) (hB : t < B) :
    Q u t * ((B+t)/(B-t)) ≤ Q u s * ((B+s)/(B-s)) := by
  have hp := sub_pos.mpr hB
  have hq := sub_pos.mpr (st.trans_lt hB)
  have ht := hs.trans st
  have hb := ht.trans_lt hB
  have ps := (positive hs (fun i => st.trans_lt (hu i))).le
  have pow := pow_le_pow_of_le_one (div_pos hp hq).le
    ((div_le_one hq).mpr (sub_le_sub_left st B)) count
  have bd := (Q_decay mean hs st hu hB).trans (mul_le_mul_of_nonneg_left pow ps)
  refine (mul_le_mul_of_nonneg_right bd (by positivity : 0 ≤ (B+t)/(B-t))).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ps
  field_simp
  nlinarith

theorem exp_bound (hs : 0 ≤ s) (hu : ∀ i, s < u i) :
    Q u s ≤ exp (-psi u 0 * s) := by
  unfold psi
  simp only [sub_zero,← sum_neg_distrib,Finset.sum_mul,Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro l _
    exact sub_nonneg.mpr ((div_le_one (hs.trans_lt (hu l))).mpr (hu l).le)
  · intro l _
    linarith [Real.add_one_le_exp (-(1/u l)*s),show 1/u l*s=s/u l by ring]

private theorem residual_base
    (mean : ∑ i, u i = Fintype.card ι * B) (count : 2 ≤ Fintype.card ι)
    (hs : 0 ≤ s) (st : s ≤ t) (hu : ∀ i, t < u i) (hB : t < B)
    (rp : 0 < r) (hw : |w| ≤ 1) (hw' : |w'| ≤ 2/(B-t)) :
    Q u t * |(w+t*w')/r| ≤ Q u s * ((B+s)/(B-s)) / r := by
  have hp := sub_pos.mpr hB
  have ht := hs.trans st
  have qp := positive ht hu
  have a : |w+t*w'| ≤ (B+t)/(B-t) := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg ht]
    refine (add_le_add hw (mul_le_mul_of_nonneg_left hw' ht)).trans ?_
    exact le_of_eq (by field_simp; ring)
  rw [abs_div,abs_of_pos rp,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ rp.le
  exact (mul_le_mul_of_nonneg_left a qp.le).trans (product_ratio mean count hs st hu hB)

theorem residual_exp
    (mean : ∑ i, u i = Fintype.card ι * B) (count : 2 ≤ Fintype.card ι)
    (hs : 0 ≤ s) (st : s ≤ t) (hu : ∀ i, t < u i) (hB : t < B)
    (rp : 0 < r) (hw : |w| ≤ 1) (hw' : |w'| ≤ 2/(B-t)) :
    Q u t * |(w+t*w')/r| ≤
      ((B+s)/(B-s) * exp (-psi u 0 * s) / (r * psi u 0)) * psi u t := by
  have hp := sub_pos.mpr (st.trans_lt hB)
  have hb := hs.trans_lt (st.trans_lt hB)
  have h0 := hs.trans st
  have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  have pp := (div_pos hc (sub_pos.mpr hb)).trans_le
    (psi_lower mean (fun i => h0.trans_lt (hu i)) hb)
  refine (residual_base mean count hs st hu hB rp hw hw').trans ?_
  calc
    _ ≤ exp (-psi u 0 * s) * ((B+s)/(B-s)) / r := by
      gcongr
      exact exp_bound hs (fun i => st.trans_lt (hu i))
    _ = ((B+s)/(B-s) * exp (-psi u 0 * s) / (r * psi u 0)) * psi u 0 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (psi_mono hu h0) (by positivity)


theorem residual_power
    (mean : ∑ i, u i = Fintype.card ι * B) (count : 2 ≤ Fintype.card ι)
    (hs : 0 ≤ s) (st : s ≤ t) (hu : ∀ i, t < u i) (hB : t < B)
    (rp : 0 < r) (hw : |w| ≤ 1) (hw' : |w'| ≤ 2/(B-t)) :
    Q u t * |(w+t*w')/r| ≤
      ((B+s) * (1-s/B)^Fintype.card ι / (r * Fintype.card ι)) * psi u t := by
  have hp := sub_pos.mpr (st.trans_lt hB)
  have hb := hs.trans_lt (st.trans_lt hB)
  have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  have ub := fun i => st.trans_lt (hu i)
  have e := Q_decay mean le_rfl hs ub (st.trans_lt hB)
  have z : Q u 0 = 1 := by simp [Q]
  have bd : (B-s)/B = 1-s/B := by field_simp
  rw [z,one_mul,sub_zero,bd] at e
  have nn : 0 < 1-s/B := sub_pos.mpr ((div_lt_one hb).mpr (st.trans_lt hB))
  refine (residual_base mean count hs st hu hB rp hw hw').trans ?_
  calc
    _ ≤ (1-s/B)^Fintype.card ι * ((B+s)/(B-s)) / r := by gcongr
    _ = ((B+s) * (1-s/B)^Fintype.card ι / (r * Fintype.card ι)) *
        (Fintype.card ι / (B-s)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((psi_lower mean ub (st.trans_lt hB)).trans (psi_mono hu st)) (by positivity)

#print axioms residual_exp
#print axioms residual_power
end KiwiLean.R411.Nodes
