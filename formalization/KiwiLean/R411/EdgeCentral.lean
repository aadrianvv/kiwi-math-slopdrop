import KiwiLean.R411.NodeDilation

/-! # The central interval for the first two derivative orders -/

namespace KiwiLean.R411
open Central NearLarge Real Polynomial Polynomial.Chebyshev Set
open Spline (D D_eval)

variable {n : ℕ} {x y t : ℝ} {F : ℝ → ℝ}

theorem slope_cos_bound (n : ℕ) (hy : y ∈ Icc (0:ℝ) 0.6) :
    |(derivative (T ℝ n)).eval y| ≤ 2*n := by
  let a := Real.arccos y
  have ha : Real.cos a = y := Real.cos_arccos (by linarith [hy.1]) (by linarith [hy.2])
  have hd := ((T ℝ n).hasDerivAt (Real.cos a)).comp a (Real.hasDerivAt_cos a)
  change HasDerivAt (fun x => (T ℝ n).eval (Real.cos x))
    ((derivative (T ℝ n)).eval (Real.cos a) * -Real.sin a) a at hd
  have he : (fun x => (T ℝ n).eval (Real.cos x)) = (fun x => Real.cos (n*x)) := by
    funext x
    rw [T_real_cos,Int.cast_natCast]
  rw [he] at hd
  have hh := congrArg abs (hd.unique ((hasDerivAt_id' a).const_mul (n:ℝ)).cos)
  rw [ha,abs_mul,abs_neg,abs_mul,abs_neg,mul_one,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hh
  have hs : 0.5 ≤ |Real.sin a| := by
    have h := Real.sin_sq_add_cos_sq a
    rw [ha,←sq_abs] at h
    nlinarith [hy.1,hy.2,abs_nonneg (Real.sin a)]
  linarith only [hh,mul_le_mul_of_nonneg_left hs (abs_nonneg ((derivative (T ℝ n)).eval y)),
    mul_le_mul_of_nonneg_right (Real.abs_sin_le_one ((n:ℝ)*a)) (Nat.cast_nonneg (α := ℝ) n)]

theorem central_slope (hn : 256 ≤ n) (hf : IntervalAdmissible n (-1) 1 F)
    (hx : x ∈ Icc (0:ℝ) 0.5) :
    |iteratedDeriv 1 F x| ≤ 0.47 * (n:ℝ)^2 := by
  have hb := scale_pos (show 1 < n by omega)
  let t := scale n 1*(1-x)
  have ht : t ∈ Icc (0.07*scale n 1) (scale n 1) := by
    unfold t
    exact ⟨by nlinarith [hx.2],by nlinarith [hx.1]⟩
  obtain ⟨u,i,grid,_,hq⟩ := chebyshev_nodes (show 1+1 < n by omega)
  obtain ⟨s,hs,hz⟩ := nearby_zero hn (by decide : 1 ≤ 37) ht grid.equation
  let y := coord (scale n 1) s
  have he : x ≤ y := by
    unfold y coord
    rw [le_sub_comm,div_le_iff₀ hb]
    exact hs.2.trans_eq (mul_comm _ _)
  have hδ : y-x ≤ 0.026 := by
    unfold y coord
    have := hs.1
    unfold t at this
    field_simp
    linarith
  have hy : y ∈ Icc (0:ℝ) 0.6 := ⟨hx.1.trans he,by linarith [hx.2]⟩
  have hd : 0 < D n (1+1) := by have : 0 < n := (by omega); unfold D; positivity
  rw [hq] at hz
  have h := node_dilation (by omega : 1 < n) hf hx.1 he (by linarith [hy.2]) (by linarith)
    ((div_eq_zero_iff.mp hz).resolve_right hd.ne')
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr : Real.exp (0.07*(1:ℕ)) ≤ 3 :=
    (Real.exp_le_exp.mpr (by norm_num : (0.07:ℝ)*(1:ℕ) ≤ 1)).trans exp_one_lt_three.le
  exact h.trans ((mul_le_mul hr (slope_cos_bound n hy) (abs_nonneg _) (by norm_num)).trans
    (by nlinarith))

#print axioms central_slope

theorem curvature_amplitude {u : Fin (n-2-1) → ℝ} {i : Fin (n-2-1)}
    (hn : 256 ≤ n) (grid : RootData n 2 u i) (hq : Q u = normalizedQ n 2)
    (ht : t ∈ Icc (u i) (scale n 2)) :
    Real.exp (0.07*(2:ℕ)) * |normalizedV n 2 t| ≤ 0.47 := by
  have hb := scale_pos (show 2 < n by omega)
  have hi := grid.pos i
  have ht' := ht.1.trans ht.2
  have hd : 0 ≤ deleted u i (u i) ∧ deleted u i (u i) ≤ 1 := by
    have hh (j) (_ : j ∈ Finset.univ.erase i) : 0 ≤ 1-u i/u j := by
      refine sub_nonneg.mpr ((div_le_one (grid.pos j)).mpr ?_)
      rcases eq_or_ne j i with rfl|hne
      · exact le_rfl
      exact (grid.first j hne).le
    exact ⟨Finset.prod_nonneg hh,Finset.prod_le_one₀ hh
      (fun j _ => sub_le_self _ (div_nonneg hi.le (grid.pos j).le))⟩
  have hV := V_le_first (by omega : 2 < n) hi.le (by rw [←hq,node_Q_zero grid.pos]) ht
  have h : Real.exp (0.07*(2:ℕ)) ≤ 1.17 := by
    have hh := Real.add_one_le_exp (-(0.07*(2:ℕ)))
    rw [Real.exp_neg,←one_div,le_div_iff₀ (by positivity)] at hh
    push_cast at hh ⊢
    linarith
  refine (mul_le_mul h hV (abs_nonneg _) (by norm_num)).trans ?_
  have he : 0 ≤ 2-u i/scale n 2 := by linarith [(div_le_one hb).mpr ht']
  rw [V_at_node (by omega) grid.pos hq,abs_mul,abs_mul,abs_neg,abs_of_pos hi,abs_of_nonneg hd.1,
    nodeWeight,abs_of_nonneg (by positivity)]
  push_cast
  field_simp
  nlinarith [hd.1,hd.2]

theorem central_curvature {u : Fin (n-2-1) → ℝ} {i : Fin (n-2-1)}
    (hn : 256 ≤ n) (grid : RootData n 2 u i) (hq : Q u = normalizedQ n 2)
    (hf : IntervalAdmissible n (-1) 1 F) (ht : t ∈ Icc (u i) (scale n 2)) :
    |iteratedDeriv 2 F (coord (scale n 2) t)| / D n 2 ≤ 0.47 := by
  have hkn : 2 < n := by omega
  have hp := scale_pos hkn
  have hi := grid.pos i
  have ht' := hi.trans_le ht.1
  obtain ⟨s,hs,hs',hδ,hz⟩ : ∃ s, u i ≤ s ∧ s ≤ t ∧ t-s ≤ 0.07*scale n 2 ∧ Q u s = 0 := by
    by_cases h : t-u i ≤ 0.07*scale n 2
    · exact ⟨u i,le_rfl,ht.1,h,node_Q_zero grid.pos i⟩
    obtain ⟨s,hs,hz⟩ := nearby_zero hn (by decide : 2 ≤ 37) (t := t) ⟨by linarith,ht.2⟩ grid.equation
    exact ⟨s,by linarith [hs.1],hs.2,by linarith [hs.1],hz⟩
  have hs0 := hi.trans_le hs
  rw [hq] at hz
  have hn' : 0 < n := by omega
  have hd : 0 < D n (2+1) := by unfold D; positivity
  have hh := node_dilation hkn hf
    (coord_bounds hp ⟨ht'.le,ht.2⟩).1
    (show coord (scale n 2) t ≤ coord (scale n 2) s from
      sub_le_sub_left (div_le_div_of_nonneg_right hs' hp.le) _)
    (coord_bounds hp ⟨hs0.le,hs'.trans ht.2⟩).2
    (by unfold coord; field_simp; linarith)
    ((div_eq_zero_iff.mp hz).resolve_right hd.ne')
  have hp' : 0 < D n 2 := by unfold D; positivity
  refine le_trans ?_ (curvature_amplitude hn grid hq ⟨hs,hs'.trans ht.2⟩)
  rw [normalizedV,abs_div,←mul_div_assoc,abs_of_pos hp']
  exact div_le_div_of_nonneg_right hh hp'.le

#print axioms central_curvature
end KiwiLean.R411
