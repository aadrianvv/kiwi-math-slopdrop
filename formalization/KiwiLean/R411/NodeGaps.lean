import KiwiLean.R411.ChebyshevNodes

/-! # A nearby Chebyshev stationary point for low orders

On an interval without a node the oscillator phase is an ordinary
arctangent. Its speed forces a zero in every interval of length .026 B
past .044 B. Together with the first node, this allows a local dilation
by at most 1.07.
-/

noncomputable section
namespace KiwiLean.R411.Central
open Set Real NearLarge

variable {n k m : ℕ} {u : Fin m → ℝ} {K A B N t : ℝ}

def quotient (u : Fin m → ℝ) (K B t : ℝ) := flux u K B t / Q u t

theorem quotient_equation (he : Equation u K B A t) (hq : Q u t ≠ 0) :
    width B t * deriv (quotient u K B) t =
    coord B t * quotient u K B t - (quotient u K B t)^2 - potential K B A t := by
  have hh := ((flux_deriv he).differentiableAt.hasDerivAt.div
    (Q_diff u t).hasDerivAt hq).deriv
  unfold quotient
  erw [hh]
  field_simp
  have hf := flux_equation he
  have hf' : flux u K B t - width B t * deriv (Q u) t - (K+1)*coord B t*Q u t = 0 := by
    unfold flux; ring
  linear_combination Q u t * hf + flux u K B t * hf'

def argument (u : Fin m → ℝ) (K B N t : ℝ) := arctan (quotient u K B t / N)

theorem argument_slope (hb : 0 < B) (hn : 0 < N) (ht : t ∈ Ioc 0 B)
    (he : Equation u K B A t) (hq : Q u t ≠ 0)
    (hp : N^2 * width B t + B ≤ 2*B*potential K B A t) :
    DifferentiableAt ℝ (argument u K B N) t ∧
    deriv (argument u K B N) t ≤ -N/(2*B) := by
  have hd : DifferentiableAt ℝ (quotient u K B) t :=
    (flux_deriv he).differentiableAt.div (Q_diff u t) hq
  have hs := (hd.hasDerivAt.div_const N).arctan
  refine ⟨hs.differentiableAt,?_⟩
  have hw : 0 < width B t := ht.1.trans_le (width_bounds hb ⟨ht.1.le,ht.2⟩).1
  obtain ⟨hx,hx'⟩ := coord_bounds hb ⟨ht.1.le,ht.2⟩
  have hw' : width B t ≤ B := by rw [width_coord hb]; nlinarith
  have hh : 2*width B t * deriv (quotient u K B) t ≤
      1 - (quotient u K B t)^2 - 2*potential K B A t := by
    rw [mul_assoc,quotient_equation he hq]
    nlinarith [sq_nonneg (quotient u K B t - coord B t)]
  have hs' : 2*B*deriv (quotient u K B) t ≤ -(N^2+(quotient u K B t)^2) := by
    apply (mul_le_mul_iff_right₀ hw).mp
    linarith only [mul_le_mul_of_nonneg_left hh hb.le,hp,
      mul_le_mul_of_nonneg_right hw' (sq_nonneg (quotient u K B t))]
  unfold argument
  rw [hs.deriv]
  field_simp
  linarith only [hs']

#print axioms argument_slope

theorem potential_threshold (hn : 256 ≤ n) (hk : k ≤ 37)
    (ht : t ∈ Icc (0.044*scale n k) (scale n k)) :
    (n:ℝ)^2*width (scale n k) t + scale n k ≤
      2*scale n k*potential k (scale n k) (speed n k) t := by
  have hb := scale_pos (show k < n by omega)
  have he : scale n k * (speed n k + ((k:ℝ)+1)^2/scale n k) = (n:ℝ)^2 := by
    rw [mul_add,mul_comm _ (speed _ _),speed_eq (by omega),mul_div_cancel₀ _ hb.ne',gap]
    ring
  have hw := ht.1.trans (width_bounds hb ⟨le_trans (by positivity) ht.1,ht.2⟩).1
  have h : 2*(k:ℝ)*(k+1)+1 ≤ 0.044*(n:ℝ)^2 := by
    nlinarith [show 256 ≤ (n:ℝ) by exact_mod_cast hn,show (k:ℝ) ≤ 37 by exact_mod_cast hk]
  unfold potential
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left h hb.le,congrArg (· * width (scale n k) t) he]

theorem nearby_zero (hn : 256 ≤ n) (hk : k ≤ 37)
    (ht : t ∈ Icc (0.07*scale n k) (scale n k))
    (he : ∀ s, Equation u k (scale n k) (speed n k) s) :
    ∃ s ∈ Icc (t-0.026*scale n k) t, Q u s = 0 := by
  let B := scale n k
  let a := t-0.026*B
  let φ := argument u k B n
  have hb : 0 < B := scale_pos (by omega)
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl : 0.044*B ≤ a := by unfold a B; linarith [ht.1]
  have ha : a < t := by unfold a; linarith
  by_contra! h
  have hd (s : ℝ) (hs : s ∈ Icc a t) : DifferentiableAt ℝ φ s ∧
      deriv φ s ≤ -(n:ℝ)/(2*B) :=
    argument_slope hb (by linarith) ⟨by linarith [hs.1],hs.2.trans ht.2⟩ (he s)
      (h s hs) (potential_threshold hn hk ⟨hl.trans hs.1,hs.2.trans ht.2⟩)
  obtain ⟨s,hs,hφ⟩ := exists_deriv_eq_slope φ ha
    (fun s hs => (hd s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).1.differentiableWithinAt)
  have hv := (hd s (Ioo_subset_Icc_self hs)).2
  rw [hφ,div_le_div_iff₀ (by linarith : 0 < t-a) (by positivity)] at hv
  have hlo : -(π/2) < φ t := Real.neg_pi_div_two_lt_arctan _
  have hhi : φ a < π/2 := Real.arctan_lt_pi_div_two _
  have hh : -(0.013*(n:ℝ)) < φ t - φ a := by linarith [Real.pi_lt_d4]
  have hw := mul_lt_mul_of_pos_right hh hb
  unfold a at hv hw
  linarith only [hv,hw]

#print axioms nearby_zero
end KiwiLean.R411.Central
