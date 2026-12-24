import KiwiLean.R411.ExactQuadraticMean
import KiwiLean.R411.SecondInterior
import KiwiLean.R411.ShiftedSplice

/-! # The second-last derivative at a stationary point

Use the local quadratic estimate to pay for the affine splice.
Keeping the distance dependence allows a cutoff at one half.
-/
namespace KiwiLean.R411.Terminal
open Collar Set
open Spline (sigma)
variable {n : ℕ} {τ v d L : ℝ} {F : ℝ → ℝ}

theorem second_local (hn : 4 ≤ n) (hf : JetClass n τ (-1) 1 F)
    (hv : v ∈ Icc (0:ℝ) 1) (hz : iteratedDeriv (n-1) F v = 0) :
    |iteratedDeriv (n-2) F v| ≤ sigma n/(4*n*((n:ℝ)-1)) + τ*(v^2/2+1/(4*(n-1))) := by
  have hd (t : ℝ) : HasDerivAt (iteratedDeriv (n-2) F) (iteratedDeriv (n-1) F t) t := by
    have hg := ((contDiff_nat_iff_iteratedDeriv.mp hf.1).2 (n-2) (by omega) t).hasDerivAt
    rwa [←iteratedDeriv_succ,show n-2+1 = n-1 by omega] at hg
  have hv' : v ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hv.1],hv.2⟩
  have h (s : ℝ) (hs : |s| = 1) :
      s*iteratedDeriv (n-2) F v - τ*v^2/2 ≤ sigma (n-2) + (τ/2)/(2*(((n-2:ℕ):ℝ)+1)) := by
    apply exact_quadratic_mean (F := fun t => s*F t) (c := -τ*v) (by omega)
      (contDiff_const.mul (hf.1.of_le (by exact_mod_cast (show n-2 ≤ n-1 by omega))))
    · intro t ht
      rw [abs_mul,hs,one_mul]
      exact hf.2.1 t ht
    intro t ht
    rw [iteratedDeriv_const_mul_field]
    have he := quadratic_remainder hv' ht hd hf.2.2
    rw [hz,zero_mul,sub_zero,abs_sub_comm] at he
    have hh := le_abs_self (s*(iteratedDeriv (n-2) F v - iteratedDeriv (n-2) F t))
    rw [abs_mul,hs,one_mul] at hh
    linarith only [he,hh]
  have he : sigma (n-2) + (τ/2)/(2*(((n-2:ℕ):ℝ)+1)) =
      sigma n/(4*n*((n:ℝ)-1)) + τ*(1/(4*(n-1))) := by
    rw [sigma_second (by omega),Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat,
      show (n:ℝ)-2+1 = n-1 by ring]
    rw [←div_mul_eq_div_div,show (2:ℝ)*(2*(n-1))=4*(n-1) by ring,mul_one_div]
  rw [abs_le]
  constructor <;> linarith only [h 1 abs_one,h (-1) (by norm_num),he]

theorem second_outer (hn : 4 ≤ n) (hτ : 0 ≤ τ) (hL : 2 ≤ L)
    (hf : JetClass n τ 0 L F) (hd : d ∈ Icc 0.5 (L/2))
    (hz : iteratedDeriv (n-2+1) F d = 0) :
    |iteratedDeriv (n-2) F d| ≤ sigma n/(4*n*((n:ℝ)-1)) + τ*(0.125+1/(4*(n-1))) := by
  obtain ⟨G,v,hg,hv,hz',he⟩ := stationary_localize (by omega) hL hf hd (by norm_num) hz
  rw [show n-2+1 = n-1 by omega] at hz'
  rw [he]
  refine (second_local hn hg ⟨hv.1,by linarith [hv.2]⟩ hz').trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (by nlinarith [hv.1,hv.2]) le_rfl) hτ)

theorem second_inner (hn : 4 ≤ n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n)
    (hf : JetClass n τ 0 L F) (hL : 2 ≤ L) (hd : d ∈ Icc (0:ℝ) 0.5)
    (hz : iteratedDeriv (n-1) F d = 0) :
    loss n τ d * |iteratedDeriv (n-2) F d| ≤ τ*d^2/2 := by
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hs : 0 < sigma n := by unfold sigma; positivity
  have hp : (0:ℝ) < (n:ℝ)-1 := by linarith
  have hm (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : 1+(-1)*t ∈ Icc (0:ℝ) L :=
    ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have ha : |(-1:ℝ)| = 1 := by norm_num
  have he : 1+(-1)*(1-d)=d := by ring
  have h := second_local hn (hf.move hn0 ha hm) (v := 1-d)
    ⟨by linarith [hd.2],by linarith [hd.1]⟩
    (by rw [rescale_jet hf.1 (by omega),he,hz,mul_zero])
  rw [moved_abs hf (by omega) ha,he] at h
  have hf' : |iteratedDeriv (n-2) F d| ≤ sigma n*(0.125+(1-d)^2/2) := by
    refine h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (by positivity))).trans ?_)
    field_simp
    nlinarith
  have hd0 := hd.1
  refine (mul_le_mul_of_nonneg_left hf' (by unfold loss; positivity : 0 ≤ loss n τ d)).trans ?_
  have h1 : loss n τ d * sigma n = τ*d^2 * (2*(2*d)^(n-2)) := by
    rw [loss,sigma,mul_pow,show d^n = d^(n-2)*d^2 by rw [←pow_add,Nat.sub_add_cancel (by omega : 2 ≤ n)],
      show (2:ℝ)^(n-1) = 2^(n-2)*2 by rw [←pow_succ,show n-2+1 = n-1 by omega]]
    field_simp
  rw [←mul_assoc,h1,mul_assoc,div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hc : 2*d ≤ 1 := by linarith [hd.2]
  have hb : (2*d)^(n-2) ≤ (2*d)^2 :=
    pow_le_pow_of_le_one (by positivity) hc (by omega)
  have hc' : (2*d*(1-d))^2 ≤ 0.25 := by
    have h' : 2*d*(1-d) ≤ 0.5 := by nlinarith [sq_nonneg (d-0.5)]
    nlinarith [mul_nonneg hd0 (show 0 ≤ 1-d by linarith)]
  linarith only [pow_le_one₀ (by positivity) hc (n := n-2),hc',
    mul_le_mul_of_nonneg_right hb (sq_nonneg (1-d))]

theorem second_half_splice (hn : 4 ≤ n) (hL : 2 ≤ L) (hl : 0 ≤ τ) (hu : τ ≤ sigma n)
    (hf : JetClass n τ 0 L F) (hd : d ∈ Icc (0:ℝ) 0.5)
    (hz : iteratedDeriv (n-1) F d = 0) :
    ∃ G : ℝ → ℝ, JetClass n τ 0 L G ∧
      |iteratedDeriv (n-2) F d| ≤ |iteratedDeriv (n-2) G 0| := by
  let a := if 0 ≤ iteratedDeriv (n-2) F d then -τ else τ
  have ha : |a| = τ := by unfold a; split <;> simp [abs_of_nonneg hl]
  obtain ⟨G,hg,he⟩ := recentered (by omega : 2 ≤ n) hl ha ⟨hd.1,by linarith [hd.2]⟩ hf
  refine ⟨G,hg,?_⟩
  have hh : (1+loss n τ d)*|iteratedDeriv (n-2) G 0| = |iteratedDeriv (n-2) F d| + τ*d^2/2 := by
    rw [he _ (by omega),second_splice_value (by omega) hf.1 hd.1 hz]
    have := mul_nonneg hl (sq_nonneg d)
    unfold a
    split
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    ring
  have hp : 0 ≤ loss n τ d := by have := hd.1; unfold loss; positivity
  apply le_of_mul_le_mul_left _ (show 0 < 1+loss n τ d by linarith)
  linarith only [hh,second_inner hn hl hu hf hL hd hz]

#print axioms second_half_splice
end KiwiLean.R411.Terminal
