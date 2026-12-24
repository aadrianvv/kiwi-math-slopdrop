import KiwiLean.R411.ScoreTest

/-! The integer checks imply all of the rational inequalities in
the fractional endpoint test. -/
namespace KiwiLean.R411.HighTable
set_option autoImplicit false

theorem second_ok {n k : ℕ} (hn : 17 ≤ n) (hk : 0 < k) (hi : k+1 < n)
    {z d p v : Fr} (h : second n k z d p v = true) : Reached n k := by
  have t := top_val (j := k) hk (show k ≤ n by omega)
  have s := top_val (show 0 < k+1 by omega) hi.le
  have r := bottom_val hk (show k ≤ n by omega)
  simp only [second,Bool.and_eq_true,Fr.le_iff,Fr.lt_iff,Fr.pow,Fr.add,Fr.div,Fr.mul,Fr.sub,
    Fr.literal,Fr.nat_val,pu_val,pl_val,lo_val,s,r,f_val,g_val (show 1 ≤ n by omega)] at h
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hz,hu⟩,hp⟩,hp'⟩,hv⟩,hv'⟩,hr⟩,hs⟩,hd⟩,hc⟩,delta⟩,test⟩ := h
  rw [max_eq_right (sub_nonneg.mpr hc)] at test
  apply reached (by omega)
  refine second_test_certificate (m := 2) (z := z.val) (d := d.val) (p := p.val) (v := v.val)
    (by omega) hk hi hz (by norm_num; exact hu) (Fr.nonneg _) hp ?_ hv hv' hr hs d.nonneg hd
    (sub_nonneg.mpr hc) ?_ ?_
  · rw [le_sub_iff_add_le]
    norm_num
    exact hp'
  · exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hz.le).trans delta
  have low := (bottom n k).down_le
  have high := (top n k).le_up
  rw [r] at low
  rw [t] at high
  have ref := ref_le (n := n) (k := k) (by omega) (by omega)
  have rpos := (bottom n k).down.nonneg
  have tpos := (top n k).nonneg
  rw [t] at tpos
  have rp := (refPow n k).nonneg
  unfold jetCorrection
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le test ?_)
  · gcongr
  · have := rpos.trans low
    have := rp.trans ref
    gcongr

#print axioms second_ok
end KiwiLean.R411.HighTable
