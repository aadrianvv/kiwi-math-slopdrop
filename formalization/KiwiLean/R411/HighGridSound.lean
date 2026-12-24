import KiwiLean.R411.HighShift
import KiwiLean.R411.HighTransfer

/-! # The ordinary intervals and the final shifted interval -/
namespace KiwiLean.R411.HighTable
open Set Polynomial Polynomial.Chebyshev RationalJets
open Spline (sigma)
variable {n k p q a b : ℕ} {F : ℝ → ℝ} {x : ℝ}

theorem final_window (hn : 17 ≤ n) (hk : k+1 < n) (hq : 0 < q)
    (ht : 0 < (jetTarget n k:ℝ))
    (ha : a ≤ 1000000) (hy : (1000000-a)*n^2 ≤ 4850000) (hb : 10000 ≤ b)
    (hm : (1000000+a)*q ≤ 100*b*(q+p)) (hc : comparison n k a b 1000000)
    (hx : (p:ℝ)/q ≤ x)
    (hf : JetClass n (sigma n) (-1) 1 F) (hz : iteratedDeriv (k+1) F x = 0)
    (hxx : x ∈ Icc (0:ℝ) 1) :
    |iteratedDeriv k F x| ≤ (jetTarget n k:ℝ) := by
  let y := (a:ℚ)/1000000
  let v := values n y (n-k)
  let c := v.2.1/v.2.2
  have hs : (1:ℚ) ≤ b/10000 := by
    have hh : (10000:ℚ) ≤ b := by exact_mod_cast hb
    linarith
  obtain ⟨h0,h1,_,h2⟩ := hc.transfer (by omega : k < n) (by norm_num) hs
  rw [ite_eq_right (by norm_num : ¬ (1000000:ℕ)=1000),one_mul] at h1
  have hp := h2.resolve_left (by norm_num)
  have hs' : (1:ℝ) ≤ b/10000 := by simpa using (Rat.cast_le (K := ℝ)).mpr hs
  apply shifted_stationary hn hk hf hz hxx (y := y) (c := c) hs'
  · have hh : (1000000+(a:ℝ))*q ≤ 100*b*(q+p) := by exact_mod_cast hm
    refine le_trans (b := ((b:ℝ)/10000)*(1+(p:ℝ)/q)) ?_
      (mul_le_mul_of_nonneg_left (add_le_add_right hx _) (by positivity))
    unfold y
    push_cast
    field_simp
    linarith only [hh]
  · have hh : (a:ℝ) ≤ 1000000 := by exact_mod_cast ha
    unfold y
    push_cast
    linarith
  · have hh := Nat.cast_le (α := ℝ) |>.mpr hy
    push_cast [Nat.cast_sub ha] at hh
    unfold y
    push_cast
    linarith only [hh]
  · exact_mod_cast hp
  · exact ht
  · obtain ⟨hg,hf,_⟩ := values_cast (by omega : 0 < n) (Nat.add_sub_of_le (by omega : k ≤ n)) y
    rw [←hg,←hf]
    simpa [y,c,v] using (Rat.cast_le (K := ℝ)).mpr h1
  obtain ⟨_,hf,hh⟩ := values_cast (by omega : 0 < n) (Nat.add_sub_of_le (by omega : k ≤ n)) y
  rw [←hf,←hh]
  exact_mod_cast h0

theorem grid_bound {t : List (ℕ × ℕ)} (hn : 17 ≤ n) (hk : k+1 < n) (hq : 0 < q)
    (ht : verifiedGrid n k p q t = true) (hp : 0 < (jetTarget n k:ℝ))
    (hf : JetClass n (sigma n) (-1) 1 F) (hz : iteratedDeriv (k+1) F x = 0)
    (hx : x ∈ Icc (0:ℝ) 1) (hu : 7*n ≤ 10*k → x ≤ 0.82)
    (hl : (p:ℝ)/q ≤ x) (hl' : (p:ℝ)/q < x ∨ p = 0) :
    |iteratedDeriv k F x| ≤ (jetTarget n k:ℝ) := by
  induction t generalizing p q with
  | nil =>
    have hh : q ≤ p ∨ (7*n ≤ 10*k ∧ 82*q ≤ 100*p) := of_decide_eq_true ht
    rcases hh with h|⟨h,h'⟩
    · have h1 : (1:ℝ) ≤ p/q := (one_le_div (by positivity)).mpr (by exact_mod_cast h)
      have := hl'.resolve_right (by omega)
      linarith [hx.2]
    have h1 : (0.82:ℝ) ≤ p/q := by
      rw [le_div_iff₀ (by positivity)]
      linarith [show (82:ℝ)*q ≤ 100*p by exact_mod_cast h']
    have := hl'.resolve_right (by omega)
    linarith [hu h]
  | cons u t ih =>
    obtain ⟨a,b⟩ := u
    rw [verifiedGrid] at ht
    split_ifs at ht with ha
    · rw [Bool.and_eq_true,decide_eq_true_eq] at ht
      obtain ⟨⟨hb,hm,hr⟩,ht⟩ := ht
      have hs : (1:ℚ) ≤ b/10000 := by
        have hh : (10000:ℚ) ≤ b := by exact_mod_cast hb
        linarith
      have hv : 0 < b := by omega
      have hw : 1+(a:ℚ)/1000 ≤ (b:ℚ)/10000*(1+(p:ℚ)/q) := by
        have h' : (1000+(a:ℚ))*10*q ≤ (b:ℚ)*(q+p) := by exact_mod_cast hm
        field_simp
        linarith only [h']
      rcases le_or_gt x ((1-(1-(a:ℚ)/1000)/((b:ℚ)/10000):ℚ):ℝ) with h'|h'
      · have hv' := ordinary (by omega : k < n) ha hs hw hr
        have hh : 0 < sigma n := by unfold sigma; positivity
        exact hv'.sound hk hh.le le_rfl hf hz hp le_rfl (mul_comm _ _).le
          (by simpa using hl) h'
      rw [show (1:ℚ)-(1-a/1000)/(b/10000) = ((b-(1000-a)*10:ℕ):ℚ)/b by
        rw [Nat.cast_sub (by omega : (1000-a)*10 ≤ b),Nat.cast_mul,Nat.cast_sub ha]
        push_cast
        field_simp
        ring,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at h'
      exact ih hv ht h'.le (Or.inl h')
    rw [decide_eq_true_eq] at ht
    obtain ⟨ha',hy,hb,hm,hc⟩ := ht
    exact final_window hn hk hq hp ha' hy hb hm hc hl hf hz hx

#print axioms grid_bound
end KiwiLean.R411.HighTable
