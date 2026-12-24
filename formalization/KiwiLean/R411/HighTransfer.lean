import KiwiLean.R411.HighNormalization
import KiwiLean.R411.WindowSound

/-! # Rational inequalities for ordinary and shifted comparison intervals -/
namespace KiwiLean.R411.HighTable
open RationalJets
variable {n k a b D : ℕ}

def jetTarget (n k : ℕ) := ratio n k * d n k

theorem transfer {g f h w s : ℚ} (hn : 0 < n) (hk : k < n)
    (hs : 1 ≤ s) (hw : 0 < w) (hh : w*h ≠ 0)
    (hf : D=1000 ∨ 0 ≤ w*h*(w*f))
    (ha : s^k * |w*h*(w*g*(w*h)-w*f*(w*f))| ≤
      w*d n k*(if D=1000 then max (w*h*(w*h)) (w*h*(w*f)*n) else w*h*(w*h))*ratio n k)
    (hb : |w*h*(w*g*(w*h)-w*f*(w*f))| ≤
      s^(n-k)*(w*d n k)*(w*h*(w*h))*ratio n k) :
    f-f/h*h = 0 ∧
    s^k * |g-f/h*f| ≤ (if D=1000 then amplitude n (f/h) else 1) * jetTarget n k ∧
    s^k * |g-f/h*f| ≤ jetTarget n k * s^n ∧ (D=1000 ∨ 0 ≤ f/h) := by
  have hd := d_pos hn k
  have hr : 0 ≤ ratio n k := by unfold ratio; positivity
  have hp := right_ne_zero_of_mul hh
  have ht := sq_pos_of_ne_zero hh
  have he : |w*h*(w*g*(w*h)-w*f*(w*f))| = w*(w*h)^2 * |g-f/h*f| := by
    rw [←abs_of_pos (show 0 < w*(w*h)^2 by positivity),←abs_mul]
    congr 1
    field_simp
  rw [he] at ha hb
  have hm : (if D=1000 then max (w*h*(w*h)) (w*h*(w*f)*n) else w*h*(w*h)) ≤
      (w*h)^2 * (if D=1000 then amplitude n (f/h) else 1) := by
    split_ifs
    · refine max_le ?_ ?_
      · rw [←sq]
        exact le_mul_of_one_le_right ht.le (le_max_left _ _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        ((le_max_left _ _).trans (le_max_right _ _)) ht.le)
      exact le_of_eq (by field_simp)
    rw [mul_one,sq]
  refine ⟨by rw [div_mul_cancel₀ _ hp,sub_self],?_,?_,?_⟩
  · have hm' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (mul_pos hw hd).le) hr
    apply le_of_mul_le_mul_left _ (mul_pos hw ht)
    unfold jetTarget
    linarith only [ha.trans hm']
  · have h2 : |g-f/h*f| ≤ s^(n-k)*jetTarget n k := by
      apply le_of_mul_le_mul_left _ (mul_pos hw ht)
      unfold jetTarget
      linarith only [hb]
    refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)).trans_eq ?_
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hk.le,mul_comm]
  exact hf.imp_right (fun h0 => by
    apply nonneg_of_mul_nonneg_right _ ht
    convert h0 using 1
    field_simp)

theorem comparison.transfer (hk : k < n) (hD : 0 < D) (h : comparison n k a b D)
    (hs : 1 ≤ (b:ℚ)/10000) :
    let v := values n (a/D) (n-k)
    let c := v.2.1/v.2.2
    let s := (b:ℚ)/10000
    let e := v.1-c*v.2.1
    v.2.1-c*v.2.2 = 0 ∧
    s^k * |e| ≤ (if D=1000 then amplitude n c else 1) * jetTarget n k ∧
    s^k * |e| ≤ jetTarget n k * s^n ∧ (D=1000 ∨ 0 ≤ c) := by
  obtain ⟨w,hw,hv⟩ := HighTable.packet_normalization hD (Nat.sub_le n k)
  have he := (hv D).1
  rw [div_self (by positivity : (D:ℚ) ≠ 0),values_one (by omega) hk.le] at he
  obtain ⟨h0,h1,h2⟩ := hv a
  have hh := row_cast hk hD h
  dsimp only at hh
  rw [he,h0,h1,h2] at hh
  exact HighTable.transfer (by omega) hk hs hw hh.1 hh.2.1 hh.2.2.1 hh.2.2.2

theorem ordinary (hk : k < n) {l : ℚ} (ha : a ≤ 1000) (hs : 1 ≤ (b:ℚ)/10000)
    (hm : 1+(a:ℚ)/1000 ≤ (b:ℚ)/10000*(1+l)) (h : comparison n k a b 1000) :
    valid n k (jetTarget n k) (jetTarget n k) l (a/1000) (b/10000) := by
  obtain ⟨hc,he,hb,_⟩ := h.transfer hk (by norm_num) hs
  have ha' : (a:ℚ) ≤ 1000 := by exact_mod_cast ha
  exact ⟨by linarith [Nat.cast_nonneg (α := ℚ) a],by linarith,hs,hm,hc,he,hb⟩

#print axioms ordinary
end KiwiLean.R411.HighTable
