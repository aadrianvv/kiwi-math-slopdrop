import KiwiLean.R411.PacketBounds
import KiwiLean.R411.RationalWindows

/-! # Eliminating the common scale in the integer inequalities -/
namespace KiwiLean.R411.RationalJets
variable {n k a b : ℕ}

theorem transfer {g f h w s : ℚ} (hn : 2 ≤ n) (hk : k < n)
    (hs : 1 ≤ s) (hw : 0 < w) (hh : w*h ≠ 0)
    (ha : s^k * |w*h*(w*g*(w*h)-w*f*(w*f))| * n*(n-1+k) ≤
      w*d n k*max (w*h*(w*h)) (w*h*(w*f)*n)*(n-1)*(n-k))
    (hb : |w*h*(w*g*(w*h)-w*f*(w*f))| ≤
      s^(n-k)*(w*d n k)*(w*h*(w*h))) :
    f-f/h*h = 0 ∧ s^k * |g-f/h*f| ≤ amplitude n (f/h) * d (n-1) k ∧
      s^k * |g-f/h*f| ≤ d n k * s^n := by
  have hn' : 2 ≤ (n:ℚ) := by exact_mod_cast hn
  have hk' : (k:ℚ) < n := by exact_mod_cast hk
  have hd := d_pos (by omega : 0 < n) k
  have hp := right_ne_zero_of_mul hh
  have ht := sq_pos_of_ne_zero hh
  have he : |w*h*(w*g*(w*h)-w*f*(w*f))| = w*(w*h)^2 * |g-f/h*f| := by
    rw [←abs_of_pos (show 0 < w*(w*h)^2 by positivity),←abs_mul]
    congr 1
    field_simp
  rw [he] at ha hb
  have hm : max (w*h*(w*h)) (w*h*(w*f)*n) ≤ (w*h)^2 * amplitude n (f/h) := by
    refine max_le ?_ ?_
    · rw [←sq]
      exact le_mul_of_one_le_right ht.le (le_max_left _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans (le_max_right _ _)) ht.le)
    exact le_of_eq (by field_simp)
  refine ⟨by rw [div_mul_cancel₀ _ hp,sub_self],?_,?_⟩
  · have hm' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (mul_pos hw hd).le)
      (by linarith : 0 ≤ (n:ℚ)-1)) (sub_nonneg.mpr hk'.le)
    have h1 : s^k * |g-f/h*f| * (n*(n-1+k)) ≤
        d n k*amplitude n (f/h)*(n-1)*(n-k) := by
      apply le_of_mul_le_mul_left _ (mul_pos hw ht)
      linarith only [ha.trans hm']
    rw [show d (n-1) k = d (n-1) k/d n k*d n k by rw [div_mul_cancel₀ _ hd.ne'],
      d_prev hn hk,div_mul_eq_mul_div _ _ (d n k),←mul_div_assoc,
      le_div_iff₀ (show (0:ℚ) < n*(n-1+k) from mul_pos (by linarith) (by linarith))]
    linarith only [h1]
  have h2 : |g-f/h*f| ≤ s^(n-k)*d n k := by
    apply le_of_mul_le_mul_left _ (mul_pos hw ht)
    linarith only [hb]
  refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)).trans_eq ?_
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hk.le,mul_comm]

theorem rowOK.transfer (hn : 2 ≤ n) (hk : k < n) (h : rowOK n k a b)
    {l : ℚ} (hy : a ≤ 1000) (hs : 1 ≤ (b:ℚ)/10000)
    (hm : 1+(a:ℚ)/1000 ≤ (b:ℚ)/10000*(1+l)) :
    valid n k (d (n-1) k) (d n k) l (a/1000) (b/10000) := by
  obtain ⟨w,hw,hv⟩ := packet_normalization (Nat.sub_le n k)
  have he := (hv 1000).1
  rw [show ((1000:ℕ):ℚ)/1000=1 by norm_num,values_one (by omega) hk.le] at he
  obtain ⟨h0,h1,h2⟩ := hv a
  have hh := row_cast hk h
  dsimp only at hh
  rw [he,h0,h1,h2] at hh
  have ha : (a:ℚ) ≤ 1000 := by exact_mod_cast hy
  exact ⟨by linarith [Nat.cast_nonneg (α := ℚ) a],by linarith,hs,hm,
    RationalJets.transfer hn hk hs hw hh.1 hh.2.1 hh.2.2⟩

#print axioms rowOK.transfer
end KiwiLean.R411.RationalJets
