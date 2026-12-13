import KiwiLean.P6b.SpreadExponent

/-! Exact collision and entropy inequalities with an additive cost Z
in units of half the squared-size sum divided by n. Z need not have
a sign before taking limits. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.Deletion Finset
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {t N : ℕ} {p Z L l : ℝ} {H : ℝ → ℝ}

def shift (N : ℕ) (m : I → ℕ) (v : I → ℝ) (i : I) :=
  ((m i:ℝ)-(N:ℝ)*v i)/Real.sqrt N

def deviation (t N : ℕ) (x : ℝ) (m : I → ℕ) (i₀ : I) :=
  (m i₀:ℝ)-(N:ℝ)*smallMass t x

def freeEnergy (H : ℝ → ℝ) (N : ℕ) (x : ℝ) (m : I → ℕ) :=
  (N:ℝ)*((∑ i, ((m i:ℝ)/N)*Real.log ((m i:ℝ)/N)) + H x)

private theorem tangent_sq {n m v L : ℝ} (hn : 0 < n)
    (hL : 0 < L) (hx : L ≤ m/n) (hy : L ≤ v) :
    residual n m v ≤ ((m-n*v) / Real.sqrt n)^2/(2*L) := by
  have hh := xlog_tangent_upper hL hx hy
  refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hh) hn.le).trans_eq ?_
  rw [div_pow,Real.sq_sqrt hn.le]
  field_simp

theorem shift_energy (i₀ : I) (hI : Fintype.card I = t+1)
    (h : Scalar.Profile H) (ht : 1 ≤ t) (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    {m : I → ℕ} (hn : 0 < N) (hs : ∑ i, m i = N)
    (hc : (∑ i, (m i:ℝ)^2) + 2*(N:ℝ)*Z ≤ p*(N:ℝ)^2) :
    (∑ i, (shift N m (branchMass t p i₀) i)^2) + 2*Z ≤
      2*(largeMass t p-smallMass t p)*deviation t N p m i₀ := by
  let a := largeMass t p
  let b := smallMass t p
  let n := (N:ℝ)
  let v := branchMass t p i₀
  let d := deviation t N p m i₀
  obtain ⟨_,_,hq,_⟩ := branch_minimizer h ht hl hu i₀ hI
  obtain ⟨_,_,_,hm,hc'⟩ := mass_equations ht hl hu
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hlin : (∑ i, (m i:ℝ)*v i) = n*p + (b-a)*d := by
    calc
      _ = ∑ i, ((m i:ℝ)*a + if i=i₀ then (m i₀:ℝ)*(b-a) else 0) := by
        refine sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i=i₀
        · subst i
          simp [v,branchMass,b]
          ring
        · simp [v,branchMass,hi,a]
      _ = _ := by
        rw [sum_add_distrib,← sum_mul,← Nat.cast_sum,hs]
        simp only [sum_ite_eq',mem_univ,ite_true]
        change n*a + (m i₀:ℝ)*(b-a) = n*p + (b-a)*((m i₀:ℝ)-n*b)
        change (t:ℝ)*a+b = 1 at hm
        change (t:ℝ)*a^2+b^2 = p at hc'
        linear_combination n*hc' - n*a*hm
  have hex : ∑ i, ((m i:ℝ)-n*v i)^2 =
      (∑ i, (m i:ℝ)^2) - 2*n*(n*p+(b-a)*d) + n^2*p := by
    rw [← hlin]
    have hq' : ∑ i, v i^2 = p := hq
    conv_rhs => rhs; rw [← hq']
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  change (∑ i, (((m i:ℝ)-n*v i)/Real.sqrt n)^2) + 2*Z ≤ 2*(a-b)*d
  simp only [div_pow,Real.sq_sqrt hn'.le,← sum_div,hex]
  rw [← le_sub_iff_add_le,div_le_iff₀ hn']
  change (∑ i, (m i:ℝ)^2) + 2*n*Z ≤ p*n^2 at hc
  linarith only [hc]

def coefficient (a b L l u : ℝ) := Real.log a - Real.log b - (a-b)/L - u/(2*l)

theorem defect_gap (i₀ : I) (hI : Fintype.card I = t+1)
    (h : Scalar.Profile H) (ht : 1 ≤ t) (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    {m : I → ℕ} (hn : 0 < N) (hs : ∑ i, m i = N)
    (hc : (∑ i, (m i:ℝ)^2) + 2*(N:ℝ)*Z ≤ p*(N:ℝ)^2)
    (hL : 0 < L) (hLa : L ≤ largeMass t p) (hLm : ∀ i, i ≠ i₀ → L ≤ (m i:ℝ)/N)
    (hl' : 0 < l) (hlb : l ≤ smallMass t p) (hlm : l ≤ (m i₀:ℝ)/N) :
    freeEnergy H N p m + Z/L ≤
      -(coefficient (largeMass t p) (smallMass t p) L l ((m i₀:ℝ)/N-smallMass t p)) *
        deviation t N p m i₀ := by
  let n := (N:ℝ)
  let v := branchMass t p i₀
  let d := deviation t N p m i₀
  let w (i : I) := shift N m v i
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have h₁ (i : I) : residual n (m i) (v i) ≤ (w i)^2/(2*L) +
      (if i=i₀ then (w i₀)^2/(2*l) else 0) := by
    by_cases hi : i=i₀
    · subst i
      rw [ite_eq_left rfl]
      have hv : l ≤ v i₀ := by simpa [v,branchMass] using hlb
      exact (tangent_sq hn' hl' hlm hv).trans (le_add_of_nonneg_left (by positivity))
    · rw [ite_eq_right hi,add_zero]
      have hv : L ≤ v i := by simpa [v,branchMass,hi] using hLa
      exact tangent_sq hn' hL (hLm _ hi) hv
  have h₂ := sum_le_sum (s := univ) (fun i _ ↦ h₁ i)
  rw [sum_add_distrib,← sum_div,sum_ite_eq',ite_eq_left (mem_univ i₀)] at h₂
  have h₃ : (∑ i, w i^2)+2*Z ≤ 2*(largeMass t p-smallMass t p)*d :=
    shift_energy i₀ hI h ht hl hu hn hs hc
  have h₄ := div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr h₃)
    (show 0 ≤ 2*L by positivity)
  have he : w i₀^2 = d*((m i₀:ℝ)/n-smallMass t p) := by
    simp [w,shift,v,branchMass,d,deviation,n,div_pow,Real.sq_sqrt]
    field_simp
  rw [he] at h₂
  unfold freeEnergy
  rw [← first_variation i₀ hI h ht hl hu hn hs]
  have h₅ := h₂.trans (add_le_add h₄ le_rfl)
  unfold coefficient
  dsimp only [v,d,n] at h₅
  simp only [deviation,div_eq_mul_inv,mul_inv] at h₅ ⊢
  linear_combination h₅

#print axioms shift_energy
#print axioms defect_gap
end
end KiwiLean.P6b.Spread
