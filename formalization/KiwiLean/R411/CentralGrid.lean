import KiwiLean.R411.CentralBounds
import KiwiLean.R411.NearLarge

/-! # The central envelope on the Chebyshev grid -/
noncomputable section
namespace KiwiLean.R411.Central
open Real Middle NearLarge

variable {n k : ℕ}

def beta (n k : ℕ) := scale n (k+1) / scale n k
def gap (n k : ℕ) := (n:ℝ)^2 - ((k:ℝ)+1)^2
def distance (n k : ℕ) := 1 - √(1 - k*((k:ℝ)+1)/n^2)
def time (n k : ℕ) := scale n k * distance n k

/-- The right hand side of (11) in the central region. -/
def bound (n k : ℕ) :=
  envelope (n-k) (scale n k) (beta n k) k (H n k) (distance n k) (time n k)
    (gap n k) (1-beta n k-1/((n-k:ℕ):ℝ))

theorem beta_from26 (hk : 26 ≤ k) (hr : 26 ≤ n-k) :
    0.92 ≤ beta n k ∧ beta n k ≤ 1 ∧ 1-beta n k-1/((n-k:ℕ):ℝ) ≤ 1/k := by
  let r : ℝ := ((n-k:ℕ):ℝ)
  let K : ℝ := k
  let N : ℝ := n
  have hr' : 26 ≤ r := by unfold r; exact_mod_cast hr
  have hk' : 26 ≤ K := by unfold K; exact_mod_cast hk
  have hr0 : 0 < r := by linarith
  have hk0 : 0 < K := by linarith
  have he : N = r+K := by unfold N r K; rw [Nat.cast_sub (by omega : k ≤ n)]; ring
  have hn : 0 < N := by linarith
  have hm : 0 < N^2-K^2 := by rw [he]; nlinarith
  have eq : beta n k = (N^2-(K+1)^2)/(N^2-K^2)*((2*K+1)/(2*K+3)) := by
    unfold beta scale
    rw [Nat.cast_add,Nat.cast_one]
    change ((N^2-(K+1)^2)/(2*(K+1)+1))/((N^2-K^2)/(2*K+1)) = _
    field_simp
    ring
  let q := (2*K+1)/(2*K+3)
  have hq : 0.96 ≤ q := by unfold q; rw [le_div_iff₀ (by positivity)]; linarith
  have hu : q ≤ 1 := by unfold q; rw [div_le_one (by positivity)]; linarith
  have hl : 1-1/r ≤ (N^2-(K+1)^2)/(N^2-K^2) := by
    rw [le_div_iff₀ hm,he]
    field_simp
    nlinarith
  have ht : 0.96 ≤ 1-1/r := by rw [le_sub_comm,div_le_iff₀ hr0]; linarith
  have hβ : (1-1/r)*q ≤ beta n k := by
    rw [eq]
    exact mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ q)
  refine ⟨le_trans (by norm_num : (0.92:ℝ) ≤ 0.96*0.96)
    ((mul_le_mul ht hq (by norm_num) (by linarith)).trans hβ),?_,?_⟩
  · rw [eq]
    exact (mul_le_of_le_one_left (by linarith : 0 ≤ q) ((div_le_one hm).mpr (by nlinarith))).trans hu
  · have hs : 1-q ≤ 1/K := by unfold q; field_simp; linarith
    change 1-beta n k-1/r ≤ 1/K
    linarith only [hβ,hs,mul_nonneg (show 0 ≤ 1/r by positivity) (sub_nonneg.mpr hu)]

theorem beta_bounds (hk : 38 ≤ k) (hr : 26 ≤ n-k) :
    0.92 ≤ beta n k ∧ beta n k ≤ 1 ∧ 1-beta n k-1/((n-k:ℕ):ℝ) ≤ 1/k :=
  beta_from26 (by omega) hr

theorem distance_from26 (hk : 26 ≤ k) (hr : 26 ≤ n-k) :
    0 ≤ distance n k ∧ distance n k ≤ 1 ∧
    distance n k * (2-distance n k) = (k:ℝ)*(k+1)/n^2 := by
  have hn : (k:ℝ)+26 ≤ n := by exact_mod_cast (show k+26 ≤ n by omega)
  have hn' : 0 < (n:ℝ) := by linarith
  have ht : (k:ℝ)*(k+1)/n^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hu : 0 ≤ (k:ℝ)*(k+1)/n^2 := by positivity
  have he := Real.sq_sqrt (sub_nonneg.mpr ht)
  unfold distance
  exact ⟨by nlinarith,by linarith [Real.sqrt_nonneg (1-(k:ℝ)*(k+1)/n^2)],by linarith⟩

theorem distance_bounds (hk : 38 ≤ k) (hr : 26 ≤ n-k) :
    0 ≤ distance n k ∧ distance n k ≤ 1 ∧
    distance n k * (2-distance n k) = (k:ℝ)*(k+1)/n^2 :=
  distance_from26 (by omega) hr

theorem time_from26 (hk : 26 ≤ k) (hr : 26 ≤ n-k) :
    H n k/2 ≤ time n k * (2-distance n k) ∧ H n k/4 ≤ time n k ∧
    beta n k * time n k ≤ ((n-k:ℕ):ℝ)-1 := by
  have hn : (k:ℝ)+26 ≤ n := by exact_mod_cast (show k+26 ≤ n by omega)
  have hn' : 0 < (n:ℝ) := by linarith
  have hk' : (26:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < scale n k := by unfold scale; exact div_pos (by nlinarith) (by positivity)
  obtain ⟨hd,hu,he⟩ := distance_from26 hk hr
  have ht : H n k/2 ≤ time n k * (2-distance n k) := by
    rw [time,mul_assoc,he,H,scale]
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)^2-k^2 by nlinarith) (Nat.cast_nonneg (α := ℝ) k)]
  refine ⟨ht,by nlinarith [show 0 ≤ time n k from mul_nonneg hp.le hd],?_⟩
  have hd' : distance n k ≤ (k:ℝ)/n := by
    have hu' : distance n k ≤ distance n k*(2-distance n k) := by nlinarith
    rw [he] at hu'
    refine hu'.trans ?_
    field_simp
    nlinarith
  rw [beta,time,← mul_assoc,div_mul_cancel₀ _ hp.ne',scale,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (show k ≤ n by omega)]
  have he' : (n:ℝ)^2-((k:ℝ)+1)^2 = ((n:ℝ)-k-1)*(n+k+1) := by ring
  rw [he',mul_div_assoc,mul_assoc]
  refine mul_le_of_le_one_right (by linarith) ?_
  refine le_trans (mul_le_mul_of_nonneg_left hd' (by positivity)) ?_
  field_simp
  nlinarith

theorem time_bounds (hk : 38 ≤ k) (hr : 26 ≤ n-k) :
    H n k/2 ≤ time n k * (2-distance n k) ∧ H n k/4 ≤ time n k ∧
    beta n k * time n k ≤ ((n-k:ℕ):ℝ)-1 :=
  time_from26 (by omega) hr

theorem distance_gap_from26 (hk : 26 ≤ k) (hr : 26 ≤ n-k) :
    0.475*k*H n k ≤ distance n k * gap n k := by
  have hn : (k:ℝ)+26 ≤ n := by exact_mod_cast (show k+26 ≤ n by omega)
  have hn' : 0 < (n:ℝ) := by linarith
  obtain ⟨hd,_,he⟩ := distance_from26 hk hr
  have hl : 0.95*((n:ℝ)^2-k^2) ≤ gap n k := by unfold gap; nlinarith
  have hu : (k:ℝ)^2/(2*n^2) ≤ distance n k := by
    refine le_trans (b := ((k:ℝ)*(k+1)/n^2)/2) ?_ ?_
    · field_simp; linarith
    · rw [← he]; nlinarith
  refine le_trans (le_of_eq ?_) (mul_le_mul hu hl (by nlinarith) hd)
  unfold H
  field_simp
  ring

theorem distance_gap (hk : 38 ≤ k) (hr : 26 ≤ n-k) :
    0.475*k*H n k ≤ distance n k * gap n k :=
  distance_gap_from26 (by omega) hr

theorem H_upper (hk : k ≤ n) (hn : 0 < n) :
    H n k ≤ k ∧ H n k ≤ 2*((n-k:ℕ):ℝ) := by
  have he := H_reverse hn (show n-k ≤ n by omega)
  rw [Nat.sub_sub_self hk] at he
  constructor
  · unfold H
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg _))
  · rw [he,mul_comm (2:ℝ)]
    have ht : ((n-k:ℕ):ℝ)/n ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.sub_le n k)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [show 0 ≤ ((n-k:ℕ):ℝ)/n by positivity]

theorem bound_upper (hk : 38 ≤ k) (hr : 26 ≤ n-k) (hp : 36 ≤ H n k) :
    bound n k ≤ 16 / √(k:ℝ) * Real.exp (1-0.23*H n k) := by
  obtain ⟨hb,hb',hδ⟩ := beta_bounds hk hr
  obtain ⟨ht,ht',hv⟩ := time_bounds hk hr
  obtain ⟨hu,hr'⟩ := H_upper (show k ≤ n by omega) (by omega)
  exact envelope_upper (by exact_mod_cast hk) hp hu hr hr' hb hb' ht hδ hv
    (distance_bounds hk hr).1 (distance_gap hk hr) ht'

theorem bound_from26 (hk : 26 ≤ k) (hr : 26 ≤ n-k) (hp : 23 ≤ H n k) :
    bound n k ≤ 17 / √(k:ℝ) * Real.exp (1-0.23*H n k) := by
  obtain ⟨hb,hb',hδ⟩ := beta_from26 hk hr
  obtain ⟨ht,ht',hv⟩ := time_from26 hk hr
  obtain ⟨hu,hr'⟩ := H_upper (show k ≤ n by omega) (by omega)
  refine envelope_flexible (by exact_mod_cast hk) hp hu hr hr' hb hb' ht hδ hv
    (distance_from26 hk hr).1 (distance_gap_from26 hk hr) ht' ?_
  have he : 4.75 ≤ √(H n k) := Real.le_sqrt_of_sq_le (by linarith)
  linarith

#print axioms bound_from26
#print axioms bound_upper

end KiwiLean.R411.Central
