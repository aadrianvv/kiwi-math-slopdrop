import KiwiLean.R411.WeightedEnergy

/-! # Equivalence of the two polynomial energies on a long interval -/

noncomputable section
namespace KiwiLean.R411.Central
open Set Real

variable {m : ℕ} {K B A H t : ℝ}

private theorem comparison {L C v q p x : ℝ} (ha : 0 < A) (hl : 0 < L)
    (hc : 0.4*(A*L) ≤ C) (hc' : C ≤ 2*(A*L)) (hx : x^2 ≤ A*L) (hp : p = L*v+x*q) :
    q^2 + p^2/C ≤ 6*(q^2+L/A*v^2) ∧ q^2+L/A*v^2 ≤ 4*(q^2+p^2/C) := by
  have hc0 := lt_of_lt_of_le (by positivity) hc
  have hh := mul_le_mul_of_nonneg_right hx (sq_nonneg q)
  have he : L/A*v^2 = (L*v)^2/(A*L) := by field_simp
  rw [he]
  constructor
  · have hs : p^2 ≤ 2*(L*v)^2 + 2*(A*L)*q^2 := by
      rw [hp]
      linarith only [sq_nonneg (L*v-x*q),hh]
    have hu := (div_le_div_of_nonneg_left (sq_nonneg p) (by positivity) hc)
    have ht : p^2/(0.4*(A*L)) ≤ 5*((L*v)^2/(A*L))+5*q^2 := by
      field_simp
      linarith only [hs]
    linarith only [hu,ht,sq_nonneg q,
      show 0 ≤ (L*v)^2/(A*L) by positivity]
  · have hs : (L*v)^2 ≤ 2*p^2 + 2*(A*L)*q^2 := by
      rw [hp]
      linarith only [sq_nonneg (L*v+2*x*q),hh]
    have hu := div_le_div_of_nonneg_left (sq_nonneg p) hc0 hc'
    have ht : (L*v)^2/(A*L) ≤ 4*(p^2/(2*(A*L)))+2*q^2 := by
      field_simp
      linarith only [hs]
    linarith only [hu,ht,sq_nonneg q]

theorem potential_bounds (hk : 0 ≤ K) (hb : 4*H < B) (ha : 0 < A) (hh : 0 < H)
    (hs : (K+1)^2 ≤ A*H) (ht : t ∈ Icc H B) :
    0.4*(A*width B t) ≤ potential K B A t ∧
    potential K B A t ≤ 2*(A*width B t) ∧
    ((K+1)*coord B t)^2 ≤ A*width B t := by
  have hb' : 0 < B := by linarith
  have ht' : t ∈ Icc 0 B := ⟨hh.le.trans ht.1,ht.2⟩
  have hw : 1.75*H ≤ width B t := by
    refine le_trans ?_ (width_mono hb' ⟨hh.le,ht.1.trans ht.2⟩ ht' ht.1)
    have he : H/B ≤ 0.25 := (div_le_iff₀ hb').mpr (by linarith)
    unfold width
    nlinarith
  have hl := (width_bounds hb' ht').1
  have he : 1.75*(K+1)^2 ≤ A*width B t := by
    linarith only [hs,mul_le_mul_of_nonneg_left hw ha.le]
  have hc := coord_bounds hb' ht'
  have hu : ((K+1)*coord B t)^2 ≤ A*width B t := by
    have hu' := pow_le_pow_left₀ (show 0 ≤ (K+1)*coord B t from mul_nonneg (by positivity) hc.1)
      (mul_le_of_le_one_right (by positivity : 0 ≤ K+1) hc.2) 2
    linarith [sq_nonneg (K+1)]
  refine ⟨?_,?_,hu⟩
  · have hp : 0 ≤ (K+1)^2/B*width B t :=
      mul_nonneg (by positivity) (ht'.1.trans hl)
    unfold potential
    linarith [sq_nonneg (K+1)]
  · have hp : (K+1)^2/B ≤ A := by
      rw [div_le_iff₀ hb']
      nlinarith
    unfold potential
    linarith [mul_le_mul_of_nonneg_right hp (ht'.1.trans hl),mul_nonneg hk (by positivity : 0 ≤ K+1)]

theorem J_comparison (z : Fin m → ℝ) (hk : 0 ≤ K) (hb : 4*H < B)
    (ha : 0 < A) (hh : 0 < H) (hs : (K+1)^2 ≤ A*H) (ht : t ∈ Icc H B) :
    0 < potential K B A t ∧
    J z K B A t ≤ 6 * (width B t ^8 * P z A B t) ∧
    width B t ^8 * P z A B t ≤ 4 * J z K B A t := by
  have hb' : 0 < B := by linarith
  have hl := (hh.trans_le ht.1).trans_le
    (width_bounds hb' ⟨hh.le.trans ht.1,ht.2⟩).1
  obtain ⟨hc,hc',hx⟩ := potential_bounds hk hb ha hh hs ht
  obtain ⟨h1,h2⟩ := comparison ha hl hc hc' hx
    (show flux z K B t = width B t * deriv (Q z) t + (K+1)*coord B t*Q z t from rfl)
  unfold J P
  rw [mul_left_comm (6:ℝ),mul_left_comm (4:ℝ)]
  exact ⟨lt_of_lt_of_le (by positivity) hc, mul_le_mul_of_nonneg_left h1 (by positivity),
    mul_le_mul_of_nonneg_left h2 (by positivity)⟩

#print axioms J_comparison
end KiwiLean.R411.Central
