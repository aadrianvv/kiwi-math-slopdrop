import KiwiLean.R411.ShortParameters

/-! # Distance and mass in the short central interval -/
namespace KiwiLean.R411.Short
open NearLarge Central Real

variable {n k r : ℕ}

theorem geometry (hn : 100 ≤ n) (hl : 4 ≤ n-k) (hu : n-k ≤ 25) :
    let r : ℝ := ((n-k:ℕ):ℝ)
    let d := distance n k
    0.3 ≤ d ∧ d ≤ 1 ∧ (1-d)^2 ≤ (2*r-1)/n ∧
    1.3*n*r ≤ gap n k ∧ (n-k ≤ 5 → 0.7 ≤ d) := by
  let r : ℝ := ((n-k:ℕ):ℝ)
  let d := distance n k
  have he : r = (n:ℝ)-k := Nat.cast_sub (by omega)
  have hr : 4 ≤ r := by unfold r; exact_mod_cast hl
  have hr' : r ≤ 25 := by unfold r; exact_mod_cast hu
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hh : (1-d)^2 ≤ (2*r-1)/n := by
    have hu : (k:ℝ)*(k+1)/n^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    unfold d distance
    rw [sub_sub_cancel,Real.sq_sqrt (sub_nonneg.mpr hu)]
    field_simp
    nlinarith [show 0 ≤ r*(r-1) by nlinarith]
  have hd : d ≤ 1 := sub_le_self _ (Real.sqrt_nonneg _)
  refine ⟨?_,hd,hh,?_,?_⟩
  · have hh' : (1-d)^2 ≤ 0.49 := hh.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    nlinarith
  · have h1 := mul_le_mul (show 0.75*r ≤ r-1 by linarith)
      (show 1.75*(n:ℝ) ≤ n+k+1 by linarith) (by positivity) (by linarith)
    unfold gap
    change 1.3*(n:ℝ)*r ≤ _
    rw [he] at h1 ⊢
    nlinarith
  intro h5
  have h5' : r ≤ 5 := by unfold r; exact_mod_cast h5
  have hh' : (1-d)^2 ≤ 0.09 := hh.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  nlinarith

theorem pre_bound (hn : 100 ≤ n) (hl : 4 ≤ n-k) (hu : n-k ≤ 25) :
    let d := distance n k
    (2-d)/(d*gap n k) ≤ pre (n-k)/(((n-k:ℕ):ℝ)*n) := by
  obtain ⟨hd,_,_,hg,h5⟩ := geometry hn hl hu
  have hn0 : 0 < n := by omega
  have hr0 : 0 < n-k := by omega
  have hd' : 0 < distance n k := by linarith
  have hg' : 0 < gap n k := lt_of_lt_of_le (by positivity) hg
  dsimp only
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  let r : ℝ := ((n-k:ℕ):ℝ)
  unfold pre
  split
  next h =>
    linarith only [mul_le_mul (h5 h) hg (by positivity) hd'.le,
      mul_le_mul_of_nonneg_right (h5 h) (show 0 ≤ ((n-k:ℕ):ℝ)*n by positivity),
      show 0 ≤ ((n-k:ℕ):ℝ)*n by positivity]
  linarith only [mul_le_mul hd hg (by positivity) hd'.le,
    mul_le_mul_of_nonneg_right hd (show 0 ≤ ((n-k:ℕ):ℝ)*n by positivity),
    show 0 ≤ ((n-k:ℕ):ℝ)*n by positivity]

theorem mass_bound (hn : 100 ≤ n) (hl : 4 ≤ n-k) (hu : n-k ≤ 25) :
    let r : ℝ := ((n-k:ℕ):ℝ)
    let x := 1-(beta n k*time n k-1)/(r-2)
    x^2 ≤ ((r-1)/(r-2))^2*(2*r-1)/n := by
  let r : ℝ := ((n-k:ℕ):ℝ)
  let d := distance n k
  let x := 1-(beta n k*time n k-1)/(r-2)
  have hn0 : 0 < n := by omega
  have hr : 4 ≤ r := by unfold r; exact_mod_cast hl
  have he : r = (n:ℝ)-k := Nat.cast_sub (by omega)
  obtain ⟨hd,hd',hs,_,_⟩ := geometry hn hl hu
  obtain ⟨_,_,hb,_,_⟩ := scale_bounds hn hl hu
  have ht : beta n k*time n k ≤ r-1 := by
    have ha : d ≤ (k:ℝ)/n := by
      have hh := Real.sq_sqrt (show 0 ≤ 1-(k:ℝ)*(k+1)/n^2 by
        rw [sub_nonneg,div_le_one (by positivity)]; nlinarith)
      have hh' : d*(2-d) = (k:ℝ)*(k+1)/n^2 := by unfold d distance; linarith only [hh]
      refine le_trans (show d ≤ d*(2-d) by unfold d; nlinarith) ?_
      rw [hh']
      field_simp
      nlinarith
    rw [time,beta,←mul_assoc,div_mul_cancel₀ _ (scale_pos (show k < n by omega)).ne',
      scale,Nat.cast_add,Nat.cast_one,he,
      show (n:ℝ)^2-((k:ℝ)+1)^2 = ((n:ℝ)-k-1)*(n+k+1) by ring,mul_div_assoc,mul_assoc]
    refine mul_le_of_le_one_right (by linarith) ?_
    refine le_trans (mul_le_mul_of_nonneg_left ha (by positivity)) ?_
    field_simp
    nlinarith
  have hx : 0 ≤ x := by unfold x; rw [sub_nonneg,div_le_iff₀ (by linarith)]; linarith
  have hx' : x ≤ (r-1)/(r-2)*(1-d) := by
    unfold x
    rw [sub_le_comm,le_div_iff₀ (by linarith)]
    have h := mul_le_mul_of_nonneg_right hb (show 0 ≤ d by unfold d; linarith)
    change (r-1)*d ≤ _ at h
    rw [time,←mul_assoc]
    have hr2 : 0 < r-2 := by linarith
    rw [mul_comm _ (r-2),mul_sub,mul_one,←mul_assoc,mul_div_cancel₀ _ hr2.ne']
    unfold d at *
    linarith
  refine (pow_le_pow_left₀ hx hx' 2).trans ?_
  rw [mul_pow,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

#print axioms pre_bound
#print axioms mass_bound
end KiwiLean.R411.Short
